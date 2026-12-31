# Growth of a gamma quotient on a strip

The archimedean normalizing factors in Arthur, *Intertwining operators
and residues I. Weighted characters*, §3, formulas (3.2)–(3.4), involve
gamma functions. When comparing opposite directions on an imaginary
twist, one encounters quotients of conjugate factors. For \(a>0\)
put
\[
  F_a(z)=\frac{\Gamma(a+iz)}{\Gamma(a-iz)} .
\]
`gammaPhase.norm_real` gives \(|F_a(x)|=1\) for real \(x\).
`gammaPhase.strip` gives constants \(\delta>0\) and \(C\geq 0\) such
that \(F_a\) is analytic at each \(z\) with
\(|\operatorname{Im} z|\leq\delta\) and
\(|F_a(z)|\leq C(a+|z|)\) there.

The proof uses the beta integral. Taking the norm inside the integral
gives \(|B(u,v)|\leq |B(\operatorname{Re}u,\operatorname{Re}v)|\).
For \(s,t\) with common imaginary part and
\(0<\operatorname{Re}s<\operatorname{Re}t\), apply this inequality to
\(u=s,\ v=t-s\). The beta formula and cancellation of the nonzero
\(\Gamma(v)\) give
\[
 \frac{|\Gamma(s)|}{|\Gamma(t)|}
 \leq \frac{|\Gamma(\operatorname{Re}s)|}{|\Gamma(\operatorname{Re}t)|}.
\]

Write \(y=\operatorname{Im}z\). Take \(s=a+iz\) and
\(t=\overline{a-iz}+1\). The hypotheses hold when
\(|y|<\min(a,1/2)\). Conjugation and the recurrence for \(\Gamma\)
give the bound \(|a-iz|\,|\Gamma(a-y)|/|\Gamma(a+y+1)|\).
The real quotient is continuous at zero, so it has a uniform bound on
a smaller closed interval. Analyticity follows from holomorphy and
nonvanishing in the right half-plane.
