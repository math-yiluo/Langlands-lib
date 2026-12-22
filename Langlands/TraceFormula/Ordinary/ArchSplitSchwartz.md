# Schwartz restriction to the norm-one subgroup

Let $G$ be real reductive of inner type with split central component
$A_G$ and norm-one subgroup $M={}^0G$. Write $g=a(g)\pi(g)$ for the
split product. Give $M$ Iwasawa data $d$ and use its spherical function
and Cartan length as weights on $M$, pulling them back along $\pi$ on
$G$. For any continuous circle character $\zeta$ of $A_G$,
`Arch.Split.restrictSchwartz` gives the continuous linear equivalence
in `Arch.SplitSchwartzStatement` between the resulting equivariant
Schwartz space on $G$ and the ordinary Schwartz space on $M$. Its maps
are
\[
     f\longmapsto f|_M,\qquad
     \varphi\longmapsto\big[g\mapsto\zeta(a(g))^{-1}\varphi(\pi(g))\big].
\]
This is the split case of the inverse central character convention of
Arthur, *A stable trace formula I*, §1, pp. 13–14 of the retained PDF.
The comparison is derived from the split factorization, the differential
formulas of `ArchSplitDerivative`, and the seminorm topology in
`Archimedean`. It makes no comparison with the spherical function of
$G$ itself.

For each extended nonnegative seminorm the proof shows both finiteness
at every input and convergence to zero as the input tends to zero. On
the source these follow from the topology theorem and finiteness in the
definition of the space. They pass to smaller bounds and to finite sums
with finite nonnegative scalar coefficients.

On restriction, include the letters of each derivative word into the
ambient Lie algebra. The supremum over $M$ is bounded by the ambient
supremum for the included words because $\pi(m)=m$. In the other
direction, the bound for the empty words follows from unitarity. Use
`Arch.exists_map_exp` to obtain a linear map on directions intertwining
exponentials for the continuous projection. Starting at the innermost
derivative, the extension formula gives a scalar multiple of an
extension plus an extension of the corresponding projected derivative.
Induction first proves the bound for left words and then for mixed
words, absorbing the projected derivatives into the source words. The
weight exponent stays fixed. This proves continuity at zero and hence
continuity of both linear maps. Equivariance and the product
decomposition show that they are inverses.
