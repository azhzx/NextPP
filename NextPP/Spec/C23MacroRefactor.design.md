# C23 宏定义与展开重构设计

## 意图

重构 NextPP 的宏定义与替换流程，支持 C23 宏语义核心能力并降低多层嵌套。聚焦宏定义与展开，不实现其余预处理指令。工业可用在此范围内指行为可预测、错误明确、测试充分、资源限制安全；不宣称完整 ISO C 预处理器。

## 已确认范围

支持对象式/函数式宏、# 字符串化、## 拼接、C23 匿名省略号可变参数、__VA_ARGS__、__VA_OPT__、普通实参预展开规则、递归抑制与 per-token hideset。C23 不包括 GNU 命名可变参数 `args...`；本实现将其作为不支持扩展拒绝。

不支持 #include、条件编译、#undef、#line、诊断/pragma/embed 等指令，也不负责完整翻译阶段或编译器扩展。输入契约为已经形成的 preprocessing token stream；当前 lexer 尚未实现 C comment 转空白、所有 preprocessing-number/header-name 分类及 phase-2 splice。调用者若输入文本依赖这些阶段，必须得到明确 unsupported-input/lex error，不可冒充符合 C23 的 token stream。字符串化只折叠 token 间 whitespace，不改 token spelling。

## 规范与算法来源

- WG14 N3096 §6.10.5.1–6.10.5.5（宏参数、#、##、可变参数、__VA_OPT__）：https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3096.pdf（PDF reader 不可用）；可读提案文字 N3033：https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3033.htm 。
- Dave Prosser X3J11/86-196 注释版：https://www2.dmst.aueb.gr/dds/pubs/jrnl/2006-DDJ-Finessing/html/Spi06j.htm；算法 PDF：https://github.com/rui314/chibicc/wiki/cpp.algo.pdf
- GCC 参数预展开、拼接、自引用：https://gcc.gnu.org/onlinedocs/cpp/Argument-Prescan.html 、https://gcc.gnu.org/onlinedocs/cpp/Concatenation.html 、https://gcc.gnu.org/onlinedocs/cpp/Self-Referential-Macros.html
- Clang 工程实现参考：https://github.com/llvm/llvm-project/blob/main/clang/lib/Lex/PPMacroExpansion.cpp

标准规定可观察语义；hideset 是内部实现策略。Prosser expand 伪码（每个 T^HS 是 token 与其 hideset）：(1) 若首 token 不是可展开宏名或宏名在 HS 中，输出该 token 并递归处理尾流；(2) 对对象宏 T^HS，形成 replacement stream 并按对象宏规则组合 hideset，再与余流 rescan；(3) 函数宏仅当下个 preprocessing token 是 `(` 时调用（空白无关），平衡括号收集实参至闭括号 token HSclose 并校验固定形参数目；可变宏的尾部 variadic 序列可为空。N3033 §6.10.3.1 示例：F(...) 的 F() 与 F(EMP) 在 EMP 空宏展开后均使 VA_OPT 省略；G(X,...) 的 G(a)、G(a,) 与 G(a,EMP) 均使 VA_OPT 省略；G(a,b,c) 保留 b,c 作为 variadic 序列。(4) 计算 invocationHS = (HS(nameToken) ∩ HS(closeParen)) ∪ {macro}；普通参数位插入预展开 actual，# / ## 操作数位插入 raw actual，处理 stringize、paste 与 placemarker；(5) 对替换 token 按来源规则传播/组合 hideset，再以 replacement ++ untouchedSuffix 重扫描。hideset 是 token 局部；不可把宏名全局附加到整条流，也不可用深度截断替代。各来源 token 的集合传播在 paste 与参数引入场景必须显式指定并用测试固定。

普通实参在替换前展开；# 与 ## 例外。`__VA_OPT__` 中 contained tokens 作为当前宏替换内容展开，空性检查需判断 variadic argument 展开是否空（F(EMPTY) 与 F() 相同省略）。字符串化折叠空白并按 C23 规则转义 string/char literal 的 spelling。paste 后须重新词法化为一个预处理 token。依据 N3033 HTML 可读提案文本及 N3096 条款；N3033 示例给出 F(), F(EMP), G(a), G(a,), G(a,EMP) 的预期。若标准规定为未定义行为，实现可报安全错误，但不声称标准强制诊断。`__VA_OPT__` 内容是否保留取决于 variable arguments absent/empty/empty after macro expansion（N3096 §6.10.4.1 p7）；空展开为 placemarker 并在 paste 后移除。实现当前按扩展后的 `__VA_ARGS__` 是否为空判定；issue 1064 指明假设性展开的副作用仍有未决讨论，当前未实现有副作用的 builtin 宏。参见 Corsix 的 N3096 §6.10.4/.4.1 minutiae 分析：https://www.corsix.org/content/va-opt-minutiae 。

## 文件架构决策

1. 拆分职责：宏数据模型、token/hideset 操作、实参收集、replacement operators、定义验证、行 token 收集、宏展开和源处理分别放在独立模块；阶段返回显式 Except，减少重复嵌套。
2. 宏模型存固定形参、可变参数描述符（C23 匿名 ... 形式）和 replacement list；定义时验证重复参数、参数语法、# 操作数和 __VA_OPT__ 位置。按 N3096 §6.10.5 核实匿名 ... 的 token 语法、__VA_ARGS__ 可用位置与保留标识符约束；GNU 命名扩展不支持。无 #undef 范围时仍需定义重复 define 的兼容性检查：相同宏定义的处理与不兼容重定义诊断分开。空形参、零实参与空 variadic 按标准判定。
3. PPToken 保留 Token、hideset、与前一 token 的空白信息。所有创建入口初始化元数据；空白支持字符串化正确折叠。输入本身必须由词法器以 phase-3 preprocessing token stream 提供；当前 Lexer 不做注释剥除/拼接且不保留空白来源，因此先扩展 lexer/injected token metadata，不能只从现有 Token.offset 推断注释、空格与行拼接。
4. 实参收集只分组不展开；保留 raw tokens 和按需缓存的 expanded tokens。括号平衡控制逗号拆分。C23 N3033 §6.10.3.1 examples establish `F(...)` with F() yields absent/empty variadic sequence; `G(X, ...)` accepts both G(a) and G(a,) and __VA_OPT__ is omitted for either; G(a,EMPTY) also omitted if EMPTY expands empty. Variadic tail `b,c` retains comma tokens. For zero-fixed `F(...)`, F(a,b) means two variadic pp tokens with a comma; F() gives empty sequence. Fixed arity must match; variadic tail may have zero pp tokens. This implementation distinguishes no fixed argument from a present empty fixed argument by signature and call parser, not by blindly mapping F() to one empty argument. Procedure-like macro only invokes if next pp token is `(`; whitespace is irrelevant.
5. 参数替换：普通形参使用 expanded 实参；紧邻 #/## 的形参使用 raw 实参；同一参数多个出现可采用不同模式。variadic 尾参保留逗号 token，绑定 __VA_ARGS__；本项目不实现 GNU 命名参数别名。
6. 字符串化：raw 实参去首尾空白、内部连续空白合一，转义内容的反斜线和双引号，生成 StringLiteral；空参数生成空字符串。
7. Paste：依 N3096 §6.10.5 的约束与替换次序拒绝首尾 ##，验证 operand 合法性。实现 placemarker；非空两侧拼接 spelling 并重词法分析，要求恰好消费一个 preprocessing token（不是任意 C token）；空侧按标准 placemarker 规则处理。多处 ## 按 replacement-list 从左至右处理，各次 paste 独立 tokenize。注释起始拼写按 pp-tokenization 规则检查；标准 UB 情形明确作为实现拒绝策略，不称诊断强制。
8. __VA_OPT__：仅允许在 variadic 宏 replacement list 的标准规定位置；匹配括号嵌套；按 N3096 §6.10.4.1 p7：若 variadic 实参缺省、空，或 macro expansion 后空，则 `__VA_OPT__(...)` 产生 placemarker；否则展开其内容（即便 VA_OPT 自身邻接 ##，内容中的参数也需适用规定展开步骤）。placemarker 参与 ## 后移除。N3096 §6.10.4.1 p7 的“hypothetical substitution”仍有 WG14 issue 1064 的副作用歧义；项目采取无副作用的等价空性判定策略，仅针对确定需要影响输出的 substitution 做完整 expansion，并记录与固定版本 Clang/GCC 差异。其内容依 C23 替换顺序继续处理参数、#、##；逐测相邻 ##、内容含普通/variadic 形参、展开为空参数形成的 placemarker、多个 variadic tokens 及逗号。GNU 命名 variadic 扩展不支持。
9. Rescan：使用 token stream cursor/等价结构，允许函数调用括号跨 replacement/source 边界。收集闭括号后依 Prosser 算法求宏名与闭括号 hideset 交集，再加入当前宏名。隐藏 token 不再展开。
10. 错误、来源与资源：区分标准要求的约束诊断、实现主动拒绝的 UB 情形和输入不支持。诊断携带主要位置、macro definition/call provenance 及可选 expansion trace。配置并分别限制 token 扫描步数、宏展开次数、最大 token 数/字符数和展开深度；超限显式报错且不暴露部分结果为成功。
11. 兼容层：保留 PreprocessorInput、tokenizer 注入、preprocess 入口，修改签名前检查调用点。

## 测试与验收

Lean 回归覆盖对象宏链/空宏；普通参数预展开及 f(f(1))；参数 raw/expanded 并用；字符串化空格、注释归一（若 lexer 支持）、引号、反斜线；paste 空/非空、paste 后名字继续展开、多个/首尾 ##、retokenize 失败和注释起始拼写；嵌套实参逗号；跨替换边界调用；未跟随 ( 的名字；A→B→A、直接/间接自引用和后续独立出现；匿名 variadic、固定参+空/省略 variadic、仅 variadic 参数表、尾逗号及多个可变实参；__VA_OPT__ 空/非空、参数、括号、逗号、#、邻接 ##、placemarker；相同/不兼容重定义；非法定义/arity；每类资源上限与错误位置。测试追踪矩阵列 N3096 条款→设计选择→用例编号，并由 CI 实际运行独立测试 target。C23 模式下对照固定版本 Clang/GCC、精确选项与最小源；标准未定义行为不作为一致性断言。

验收：独立测试 target 可运行并纳入 CI，lake build 通过，全部新增回归通过；资源耗尽不静默成功且诊断有位置。对 EOF 未闭合 function invocation 明确错误/恢复策略；无法被展开的 identifier 保留为 token。Review 重点：完整 hideset 来源规则、raw/expanded 参数分路、placemarker、跨边界重扫描、输入能力声明与限制。

## 当前实现状态（未完成，不代表完整 C23 一致）

实现层已有：checked expansion 显式报告 fuel/输出长度/token 长度/arity/未闭合调用错误；普通参数按 context prescan，匿名 variadic 与 `__VA_ARGS__`、字符串化、paste/placemarker、常见 `__VA_OPT__`、函数调用闭括号 hideset 交集和重定义检查有回归覆盖。测试位于 `NextPP/Spec/C23MacroTests.lean` 及关联的 macro/VA_OPT suites；`c23MacroTests` 由 `NextPP/Spec/MacroTestRunner.lean` 聚合，CI 明确运行该 target。

`Preprocessor.lean` 已变为带模块说明的 facade，核心职责拆到 `Types`、`TokenOps`、`MacroArguments`、`Replacement`、`Definition`、`LineTokens`、`Expansion` 和 `Source` 模块。宏参数及行 token 收集使用反向累积，避免在扫描循环中反复追加列表；宏定义解析按阶段拆成具名函数；replacement-list 验证改为有 fuel 的递归函数，不再使用 `partial`。`EnvironmentSemantics.lean` 定义 association-list 查找关系，并证明实现与该关系等价且查找确定；`ExpansionSemantics.lean` 证明被 hideset 屏蔽的宏不可展开、函数式宏必须紧跟调用左括号，以及在资源上限内完全惰性的 token stream 展开后保持不变。`Properties.lean` 还证明宏环境更新对当前/其他名字的查找性质、hideset 交集的成员刻画、token 标记不改变 token 本体、replacement 相容性自反性等不变量。这仍不是完整的声明式宏展开语义，也没有 executable-to-spec 的端到端正确性定理；不能据此声称已经形式化证明了 C23 宏展开。

仍未达到工业/完整 C23：fuel 在递归上逐 token 递减，但实参预扫描/替换有各自派生预算，尚非单一全局总工作计数；hideset 交集用于调用与 paste，但 token 来源传播、实参继承与对象宏自引用等完整 Prosser 算法仍需系统测试。rescan 跨 replacement/source 边界有案例，复杂嵌套调用尚需验证。`__VA_OPT__` 常见空/非空、stringize/paste、placemarker 链已有独立 guards；尚需覆盖所有连续 `##` 与标准歧义交互。Lexer 按行收集 token 并记录水平空格及换行 whitespace；注释转空白、行拼接、phase-3 完整性、扩展 token provenance 未实现。兼容重定义检查为本实现规则；错误位置/trace、N3096 条款追踪矩阵、固定版本 Clang/GCC 完整差分仍未完成。

以下设计项仍不完整，不能据当前 guards 宣称已实现：统一全局展开工作预算和最终输出总量限制、完整源位置/expansion trace、Prosser 对象宏/实参/paste 全部 hideset 来源传播、复杂嵌套边界 rescan、全部 C23 `#`/`##` + `__VA_OPT__` 约束及连续 paste 标准歧义、phase-3 注释和行拼接，以及实现对完整声明式语义模型的正确性证明。