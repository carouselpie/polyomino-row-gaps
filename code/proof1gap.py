import sympy as sp
x,g=sp.symbols('x g',positive=True)
T,U=sp.symbols('T U')
# Lemma 1: stacks F(s)=sum_c F_c s^c with F_c = x^c (alpha + beta (c-1)), alpha=1+U, beta=T
eqs=[sp.Eq(T, x/(1-x)*(1+U) + x**2/(1-x)**2*T), sp.Eq(U, x/(1-x)**2*(1+U) + 2*x**2/(1-x)**3*T)]
sol=sp.solve(eqs,[T,U]); Ts=sp.factor(sol[T]); Us=sp.factor(sol[U])
print("T =",Ts); print("U =",Us)
D=1-5*x+7*x**2-4*x**3
print("T equals Temperley x(1-x)^3/D:", sp.simplify(Ts - x*(1-x)**3/D)==0)
al=1+Us; be=Ts
# Lemma 2: bridging placements for a bar of length c over gap g: max(c-g-1,0)
S1=x/(1-x)**2; S2=x*(1+x)/(1-x)**3
H=x**(g+1)*((al+be*g)*S1+be*S2)        # H_g = sum_c F_c (c-g-1)^+
# check H_g against direct sum for a few g by series
def Fc(c): return x**c*(al+be*(c-1))
for gg in (1,2,3):
    direct=sum(Fc(c)*(c-gg-1) for c in range(gg+2,30))
    print(f"H_{gg} closed form matches direct sum:", sp.simplify(sp.series(H.subs(g,gg)-direct,x,0,25).removeO())==0)
P=sp.simplify(x*((al)*S1+be*S2)); Q=sp.simplify(x*be*S1)   # H_g = x^g (P + Q g)
g0=lambda r: r/(1-r); g1=lambda r: r/(1-r)**2; g2=lambda r: r*(1+r)/(1-r)**3
SH=sp.simplify(P*g0(x)+Q*g1(x))
SH2=sp.simplify(P**2*g0(x**2)+2*P*Q*g1(x**2)+Q**2*g2(x**2))
W1=x**2/(1-x)**2; W2=2*x**2/(1-x)**3
G0=Ts; G1=2*Us-2*Ts
L1=sp.factor(sp.together(W2*2*G0*SH + W1*(2*G1*SH - 3*SH2 + 2*SH)))
print("\nL1(x) =",L1)
num,den=sp.fraction(L1)
print("denominator factored:",sp.factor(den))
ser=sp.series(L1,x,0,21).removeO()
coeffs=[ser.coeff(x,n) for n in range(1,21)]
print("series:",coeffs)
brute=[0,0,0,0,2,20,128,659,2988,12505,49626,189840]
print("matches brute force n<=12:",coeffs[:12]==brute, "| n=20 value:",coeffs[19], "(brute force: 4865752993)")

