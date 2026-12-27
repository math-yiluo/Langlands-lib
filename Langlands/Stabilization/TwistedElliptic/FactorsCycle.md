# From the cover equations to a cycle

The module `Langlands.Stabilization.TwistedElliptic.FactorsCycle` applies `LiftedCocycle` to the
geometric adelic points of `AdelicAbelianization`. The aim is to justify the passage from the
cover equations `AdelicPair.Factors.Defects` to the actual cycles of `CoeffComplex`, including
local constancy before taking any quotient. The group computation comes from the enlarged pair
in Labesse (2004), IV.2, p. 513, with the signs specified in `AdelicAbelianization`.

## Projection and the acting subgroup

`LiftedConjugation.project` proves that an output \(y\) of lifted conjugation of \(x\) by \(h\)
projects to \(h\rho(x)h^{-1}\), provided the allowed ambiguity centralizes the image of
\(\rho\) on every test scheme. Pull back along the fppf cover in the definition, writing
\(y=kxk^{-1}\) there. Then \(h\rho(k)^{-1}\) commutes with \(\rho(y)\). Conjugating
\(\rho(y)=\rho(k)\rho(x)\rho(k)^{-1}\) by this element proves the equality on the cover.
The covering map is an epimorphism, so the equality descends.

For `ambient_project` the ambiguity lies in the center. For `stable_project` it centralizes
the enlarged stabilizer \(A\). The cover square `R.square` rewrites the stable projection
as the composite through \(I\) (`stableCover_eq`). The identity \(j^{-1}(A)=I\) then
puts its image in \(A\) on every test scheme (`stableCover_mem`). The relation
`P.intersection` puts the toral discrepancies there as well (`toral_mem_range`), and
`action_mem_range` gives stability under Galois. Thus the two forms of the action needed for
these factors are obtained from the **hypothesis** `LiftedConjugationStatement` by
`stable_action` and `ambient_action`.

## Local constancy

`locallyConstant_d` fixes \((\sigma,\tau)\) and restricts to a neighbourhood on which the
toral factor at \(\sigma\), the three values of \(k\) at \(\sigma,\tau,\sigma\tau\), and
the transform of \(k_\tau\) by \(\sigma\) stay constant. This uses the continuity of the
projections and multiplication, the local constancy in the factors, and the open stabilizer
of a point of the smooth affine stable cover (`isLocallyConstant_action_stable`). Uniqueness
of the lifted conjugate makes the intermediate point in the stable defect equation constant.
Cancel the common factors and use injectivity of the torus embedding to get constancy of
\(d\) on this neighbourhood. `locallyConstant_w` uses the same argument with a single
Galois variable and the orbit of \(X\) on the ambient cover.

## The differential

`stable_cycle` assumes that lifted conjugation by the enlarged stabilizer torus fixes the
stable covering torus. `ambient_cycle` uses the corresponding fact for the enlarged ambient
torus and compatibility of the two lifts through `R.lift`. With the action hypothesis, these
are precisely the inputs to `LiftedCocycle.stable_cocycle` and `LiftedCocycle.ambient_cocycle`.
The identities `map_lift`, `map_tsc` and `map_s` express the commutative squares on points.

For `quotient_cycle`, write \(q_\sigma=P.s(B.s_\sigma)\) in the enlarged torus and
\(r'=P.\mathrm{incl}\circ R.r\). The calculation `LiftedCocycle.toral_action` gives
\({}^\sigma t=q_\sigma^{-1} r'(w_\sigma)t\). The quotient map \(P.v\) kills \(q_\sigma\)
by `P.quotient` and the description of the kernel on points (`v_s`). It restricts to
\(R.v\) by `P.v_spec`. Hence
\[
 {}^\sigma(P.v(t))=R.v(R.r(w_\sigma)) P.v(t).
\]
`triple_mem_cycles` combines these five conclusions. It presupposes the two defect equations
and the indicated geometric hypotheses.
