# Proof of general position for twisted Levi perturbations

`Langlands.TraceFormula.Local.arthurPosition` proves
[`ArthurPositionStatement`](ArthurPositionStatement.md), the neutral-centralizer
comparison used just after (2) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, printed p. 186 (`moeglin-waldspurger-2016-twisted-stabilization-1`).

Fix a twisted Levi point with coordinate \(p\in M(F)\). Write \(i:M\to G\)
for the Levi inclusion, \(j\) for the twisted chart `X.A.point`, and
\(c(t)=\texttt{X.cen}\ t\) for the central perturbation. With the split
adjoint identities of `ArthurData.HasAdjointWeights`, for \(t\) sufficiently
close to one off all the restricted root walls we have
\[
  G_{j(c(t)p)}=i(M_p).
\]
Here subscripts denote algebraic identity components of twisted
centralizers. The equality compares their images on every test scheme.
The neighbourhood can depend on \(p\) and works for all choices of smooth
affine centralizer models.

## Excluding a finite spectrum

Let \(A\) denote the ambient twisted adjoint differential at \(j(p)\).
For each nonzero restricted root \(\alpha\), the scalar
\(\chi_\alpha(t)^{-1}\) tends to one because evaluation is a finite product of
integral powers of units. The set of eigenvalues of \(A\) in the ground field
other than one is finite and closed. Thus eventually the scalar avoids this
set. The condition
\(\lvert\chi_\alpha(t)-\chi_\alpha(t)^{-1}\rvert_F\ne 0\) excludes one
itself. In `eventually_avoids` we intersect these finitely many eventual
conditions in the filter of neighbourhoods of one within `offRootWalls`.
The nonzero exponent hypothesis separately gives nontriviality of this
filter by [`arthurApproach`](ArthurApproachProof.md).

Suppose \(x\) is fixed by the ambient twisted adjoint differential at the
perturbed point. The weight identity gives
\[
 \pi_\alpha x=\chi_\alpha(t) A(\pi_\alpha x).
\]
If \(\pi_\alpha x\ne0\), it is an eigenvector for the excluded scalar. Thus all
these images vanish. By the joint kernel hypothesis \(x=di(y)\) for the Levi
inclusion \(i\). Its differential is injective because \(i\) is a closed
immersion. The weight identity on the Levi therefore says exactly that \(y\)
is fixed by the twisted adjoint differential at \(p\) in the Levi. Conversely,
any such fixed vector maps to a fixed vector at the perturbation.

## From Lie algebras to group schemes

For both \(p\) in the Levi and \(j(c(t)p)\) in the ambient group,
`exists_centralizer` represents the fixed subgroup of twisted conjugation
by a closed subgroup. This subgroup inherits affineness and local finite type,
so `affineCartierSmooth` gives smoothness in characteristic zero.
`closed_neutral` transfers closedness along the unique comparison of two
representatives and composes with the closed inclusion of the identity
component. By [`fixedTangent`](../../Endoscopy/SimultaneousTransfer/FixedTangent.md),
the fixed vectors just compared are the tangent images of the corresponding
identity components (`mem_neutral_iff`).

For a smooth connected affine source \(H\) mapping to the ambient group, `range_le`
compares its tangent image with that of a closed subgroup \(K\). Pulling \(K\)
back to \(H\) gives a closed subgroup with full tangent space when the first
image is contained in the second. This pullback is smooth by Cartier's theorem.
`RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top` now gives all
of \(H\). The argument is the intersection method also used in
[`Langlands.GroupScheme.Lie.ProperGeneratedSubgroup`](../../GroupScheme/Lie/ProperGeneratedSubgroup.md).

Applying this containment twice proves equality of the subgroup functors of
the two neutral centralizers in the ambient group. The resulting containment
in the Levi gives `EquisingularAt` by `liftOfLE` for the represented
Levi subgroup. This argument concerns the neutral subgroups only. The
existence of the limit of weighted orbital integrals in (2) is a separate
question.
