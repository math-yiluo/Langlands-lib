# Smooth cutoffs on a real reductive quotient

For the compact approximation of central-character Schwartz functions
in `Archimedean`, the truncating factor should be invariant under the
central subgroup and approach one on larger and larger quotient balls.
This construction adapts `RealReductive.SchwartzCompactApproximation`
to a continuous, open, surjective homomorphism \(\pi:G\to Q\) of real
reductive groups. It is a step towards the approximation in the spirit
of Knapp, *Representation Theory of Semisimple Groups*, p. 450,
Proposition 12.16(a).

`Arch.exists_map_exp` gives a real-linear \(D\) such that
\(\pi(\exp X)=\exp(DX)\) for every continuous homomorphism. As in
`FiniteCentralCoverLieEquiv`, existence and uniqueness of one-parameter
generators give \(D\) and its homogeneity. Applying continuity to the
exponential product formula gives additivity.

In `Arch.Cutoff` write \(u:Q\to B^\times\) for the given linear
realization and set
\[
 P_a(q)=a\,(u(q),u(q)^{-1})\in B\times B .
\]
`scaled` is this map. At nonzero scale it is a closed embedding.
Compactness of the Cartan-length sublevels gives nonzero scales \(a_n\)
such that \(\|P_{a_n}(q)\|<1\) when \(\sigma(q)\le n\).
`smooth_comp` checks smoothness on \(G\) of the composite of
\(P_a\circ\pi\) with any smooth scalar profile. In exponential charts
the two factors involve exponentials of \(DX\) and \(-DX\).

`IsError` describes sequences
\[
 e_n(g)=F(P_{a_n}(\pi g))
\]
for one smooth profile \(F\) vanishing on the open unit ball and
constant outside the closed ball of radius two. Each sequence is
uniformly bounded and invariant under left translation by the kernel.
For \(Y=DX\), a left invariant derivative replaces \(F\) by its
derivative along \((p_1Y,-Yp_2)\) and a right invariant derivative
uses \((Yp_1,-p_2Y)\). These are linear vector fields independent of
the scale. The profile conditions persist, so `IsError.mixed` gives
the same description for each mixed derivative.

`exists_error` chooses the profile to be one minus a smooth bump.
Thus \(1-e_n\) equals one on the length sublevel of radius \(n\).
Its support modulo \(\ker\pi\) lies in the image in \(G/\ker\pi\)
of the compact preimage of the closed ball of radius two under
\(P_{a_n}\). The map from \(Q\) to the coset space used here is
continuous by the quotient property of \(\pi\).
