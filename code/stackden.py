import sympy as sp
x=sp.symbols('x'); D=1-5*x+7*x**2-4*x**3
T=x*(1-x)**3/D; U=x*(1-2*x+2*x**2)/D
p0,p1,q0,q1=sp.symbols('p0 p1 q0 q1')
X0=x/(1-x); X1=x**2/(1-x)**2; Y0=x/(1-x)**2; Y1=2*x**2/(1-x)**3
sol=sp.solve([sp.Eq(p0,1+q0*X0+p0*X1),sp.Eq(p1,q1*X0+p1*X1),sp.Eq(q0,q0*Y0+p0*Y1),sp.Eq(q1,1+q1*Y0+p1*Y1)],[p0,p1,q0,q1])
for name,e in [("alpha-beta",1+U-T),("beta",T),("K00",sol[q0]-sol[p0]),("K10",sol[q1]-sol[p1]),("K01",sol[p0]),("K11",sol[p1])]:
    print(f"{name:10s} =", sp.factor(sp.simplify(e)))
