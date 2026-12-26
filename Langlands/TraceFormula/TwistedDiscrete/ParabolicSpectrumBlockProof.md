# Parabolic blocks of a twisted convolution operator

`Langlands.TraceFormula.TwistedDiscrete.parabolicSpectrumBlock` proves
`ParabolicSpectrumBlockStatement`. It is
`parabolicSpectrumBlock_of_pullback`, which derives the block statement from
`ParabolicSpectrumPullbackStatement`, applied to the Library's proof
`parabolicSpectrumPullback` of that statement.

Write \(\rho\) for `canonicalL2RightAction`, \(R=R(f)\) for
`canonicalIntegratedAction` of a test function integrable for the Haar
measure, and \(P_Y\) for the orthogonal projection (`starProjection`) onto
\(W=L^2_Y\), the `parabolicSpectrum` of a standard inducing parabolic \(Y\).
Each of these subspaces is a topological closure, hence complete, so its
orthogonal projection exists.

## Two facts about orthogonal projections

* `starProjection_congr`: equal closed subspaces have equal orthogonal
  projections.
* `starProjection_map_of_mem_iff`: let \(U\) be a linear isometric
  equivalence of a complex inner product space with \(f\in V\iff Uf\in W\).
  Then \(P_W U=U P_V\). Indeed \(U P_V x\in W\), and for \(w\in W\) one has
  \(U^{-1}w\in V\), so
  \(\langle w, Ux-UP_Vx\rangle=\langle U^{-1}w, x-P_Vx\rangle=0\).
  `Submodule.eq_starProjection_of_mem_of_inner_eq_zero` identifies
  \(UP_Vx\) with \(P_W(Ux)\).

## Right translation and convolution

`parabolicSpectrum_rightAction_mem` (module `ParabolicSpectrumInvariance`)
shows that \(\rho(g)\) maps \(W\) into itself for every adelic point \(g\).
Each \(\rho(g)\) preserves norms (`norm_canonicalL2RightAction`), so
`Langlands.Analysis.starProjection_map_comm` gives
\(P_Y\rho(g)=\rho(g)P_Y\). Hence \(P_Y\) commutes with every right
translation, and `canonicalIntegratedAction_mem_bicommutant` gives
\(P_YR=RP_Y\).

## The twisted operator

Write \(V=L^2_X\) for the source spectrum. The isomorphism
\(e\colon Y.P\to X.P\) satisfies \(p_X\circ e=\tau^{-1}\circ p_Y\).
Thus \(\tau^{-1}\) carries the parabolic of \(Y\) onto that of \(X\).
The remaining transport hypotheses identify the Levi, unipotent radical
and compact subgroup of \(Y\) with those of \(X\) in the same direction.

On vectors, the unitary \(U\) first multiplies by the continuous unitary
character \(\chi\), trivial on \(A_G G(F)\), and then pulls back along
\(\tau^{-1}\). This sends \(V\) onto \(W=L^2_Y\). Put \(T=RU\).
Applying `ParabolicSpectrumPullbackStatement` to \(X\), \(Y\), the transport
data and \(\chi\) gives both the membership criterion and covariance.

* \(f\in V\iff Uf\in W\).
* \(\rho(g)Uf=\chi(\tau^{-1}g)\,U\rho(\tau^{-1}g)f\) for all adelic points
  \(g\) and all \(f\).

`TwistCovariant` asks for \(\rho(\tau g)U=\chi(g)U\rho(g)\). It follows by
applying the second identity at the point \(\tau g\) (`adelicPointsIso`) and
cancelling \(\tau^{-1}\tau g=g\) with `AdelicGroupAutomorphism.map_comp_apply`
and `AdelicGroupAutomorphism.map_id_apply`. The first identity and
`starProjection_map_of_mem_iff` give \(P_YU=UP_X\), so
\[
 P_YT=P_YRU=RP_YU=RUP_X=TP_X .
\]

## Blocks for another standard parabolic

Let \(Z\) be another standard inducing parabolic with the same induction data
as \(Y\) and \(B=L^2_Z\). `Global.spectralDecomposition`, applied to the
minimal parabolic, \(Y\) and \(Z\), gives \(W=B\) if \(Y\) and \(Z\) are
associate and \(W\perp B\) otherwise.

* If they are associate, `starProjection_congr` gives \(P_Z=P_Y\), and
  \(P_ZT=TP_X\) is the identity of the previous section.
* Otherwise \(P_ZTP_X=P_ZP_YT\) by the same identity, and \(P_ZP_Y=0\)
  because the subspaces are orthogonal
  (`Submodule.IsOrtho.starProjection_comp_starProjection`).
