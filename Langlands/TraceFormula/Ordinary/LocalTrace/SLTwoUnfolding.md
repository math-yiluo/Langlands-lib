# Geometric unfolding for SL₂ at a finite cutoff

Let $G=\mathrm{SL}_2(F)$ for a locally compact nontrivially normed ultrametric
field, $M$ its diagonal subgroup and $s(q)$ the representative of $q\in G/M$.
The measures $dg,dt$ are Haar measures and $dq$ satisfies the quotient formula
`IsWeilQuotient`. Assume $dt,dq$ are σ-finite. The separate hypothesis
`IsWeylIntegral` is the ordinary Weyl formula in the conventions of
`SLTwoGeometric`. For every $dg$-integrable complex $\psi$ it requires
\[
 \int_G\psi\,dg=\int_{G_{\rm ell}}\psi\,dg+
 \tfrac12\int_M |D(\gamma)|_F\int_{G/M}
 \psi(s(q)\gamma s(q)^{-1})\,dq\,dt(\gamma).
\]
Here $D=4-\operatorname{tr}^2$ and the split Weyl group has order two.
The formula keeps the elliptic locus as a subset of $G$. This hypothesis
involves one function and no cutoff or trace distribution.

For continuous tests with common central character and compactly supported
$f_1$, `truncatedKernel_eq_unfolded` computes the central kernel at a lattice
parameter $T$, assuming integrability of the split density times its torus
cutoff. It uses the measure $\nu$ pushed forward from $dg$ for both central
quotient integrals. The calculation derives the two terms of `unfoldedGeometric`
from `truncatedKernel_eq_groupTruncation` by applying the displayed formula to
`truncatedConjugacy`, the function
\[
 x\longmapsto\int_G f_1(x)\overline{f_2(y^{-1}xy)}\,u(y,T)\,dg(y).
\]
`integrable_groupDensity` gives its integrability by Fubini and also handles
the restriction to the elliptic set.

For $x=s(q_1)\gamma s(q_1)^{-1}$, the $y$-integral is absolutely convergent
at each $x$ by continuity and compactness of the cutoff. `integral_weil_inv`
puts $y=s(q_1)t s(q_2)^{-1}$. Since $\gamma$ and $t$ commute, the argument of
$f_2$ reduces to $s(q_2)\gamma s(q_2)^{-1}$. The $t$-integral therefore gives
exactly `orbitalCutoff`. `splitTruncation_eq_weyl` applies Fubini first across
$M$ and then across the two copies of $G/M$ for almost every $\gamma$.

`geometricSide_of_weyl` deduces the preliminary geometric expansion with the
lattice weight. It requires the norm-one subgroup of $M$ to have mass one,
a positive generator $\ell$ of the height lattice, constant-term uniqueness
at chamber parameter one and $0<\delta\le 2$. It assumes absolute integrability
of the elliptic density and the split density with weights $1$ and $v$, where
$v$ uses $\ell^{-1}$ times Lebesgue measure. `splitTruncation_hasConstantTerm`
then supplies cutoff integrability at every parameter. The result follows from
`geometricSide_of_unfolding` in `SLTwoUnfolded`.
