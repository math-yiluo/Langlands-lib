# Continuous hypercohomology in total degree zero

`CoeffComplex.H0` implements the cohomology operation used in Labesse,
*Stable twisted trace formula*, IV.1, p. 509, for a complex of three
abelian groups with discrete Galois action. The formulas below come from
totalizing the inhomogeneous cochains of the coefficient complex. In this
module \(\Gamma\) can be any topological group.

Write \(A\xrightarrow{f}B\xrightarrow{g}C\) in degrees \(-2,-1,0\),
with equivariant maps and trivial composite. A total cocycle consists of
\(a:\Gamma^2\to A\), \(b:\Gamma\to B\) and \(c\in C\).
The first two maps are locally constant, which is continuity with
discrete coefficients. The equations are
\[
\begin{aligned}
 \sigma a(\tau,\upsilon)\,a(\sigma,\tau\upsilon)
   &=a(\sigma\tau,\upsilon)\,a(\sigma,\tau),\\
 \sigma b(\tau)\, b(\sigma)&=f(a(\sigma,\tau))\,b(\sigma\tau),\\
 \sigma c&=g(b(\sigma))\,c .
\end{aligned}
\]
Write \(\partial\) for the inhomogeneous group differential. A boundary
has the form
\[
  (\partial u,\ f(u)\,\partial v,\ g(v))
\]
for a locally constant \(u:\Gamma\to A\) and \(v\in B\).
These signs amount to inverting the \(A\)-coordinates in the convention
\(\partial+(-1)^p d\) in group-cochain degree \(p\), where \(d\) is the
coefficient differential in additive notation.

`cycles` is the subgroup cut out by continuity and the three equations.
`boundaries` pulls the range of `boundary` back along the subgroup
inclusion. Thus `H0` is a quotient group. The quotient formula makes
sense prior to checking continuity of the actions. For a topological
group and `DiscreteAction`, `toCycles` checks that the whole range
consists of continuous cocycles. In particular the term
\((\sigma,\tau)\mapsto \sigma u(\tau)\) is locally constant by first
fixing the value of \(u\) near \(\tau\), then using local constancy of
that value's orbit map near \(\sigma\).

`edge` sends invariant elements of \(C\) to classes of \((1,1,c)\).
For an equivariant cochain map `Map.onH0` applies the three coefficient
homomorphisms to a representative. The construction checks the cocycle
equations by equivariance and sends a boundary to the boundary of the
images of \(u,v\), so it descends to the quotient.
