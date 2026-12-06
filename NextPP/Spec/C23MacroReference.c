/* Defined-behavior C23 macro examples used as a compiler reference. */
#define EMP
#define S(x) #x
#define CAT(x,y) x ## y
#define O foo ## bar
#define V(x,...) #x __VA_OPT__(,) __VA_ARGS__
#define M(x,...) #__VA_OPT__(x ## x)
#define F(x) S(a x)
#define A B
#define B A
#define ALIAS ID
#define ID(x) x
O
CAT(foo,bar tail)
CAT(,bar)
CAT(foo,)
S(a
b)
F(b)
V()
V(a)
V(a,)
V(a,EMP)
V(a,b,c)
M(p,flag)
M(p)
ALIAS(ok)
A
