# Real and complex Levi coordinates and the two radical determinants

The normalization of the orbital identity in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.1, p. 56
requires a change of unipotent variables and a comparison of discriminants.
`ArchFactorsStatement` gives these requirements on real and complex
points. It is an internal formulation of the comparison for the positive
half modulus in Waldspurger, *La formule des traces locale tordue*,
§5.4, p. 125. Its algebraic coordinates parallel
`SimultaneousTransfer.LeviCoordinates`.

## Geometric inputs

Work over `F` with `RCLike F` and use affine groups of finite type.
`ArchLevi α β` specifies a parabolic in `G` with rational Levi `M`,
geometric unipotent radical `U`, and an isomorphism from `M × U`
to the parabolic by multiplication. Write `i` for the inclusion on Levi
points. The Levi origin maps to `z`, so that the twisted inclusion is
`j(m) = i(m) z`. The ambient automorphism at `z` restricts to the Levi
automorphism `β`. Each ambient automorphism at `j(m)` restricts to the
specified algebraic automorphism `action m` of `U`. Finally a compact
subgroup `K` is given with `G(F) = i(M(F)) U(F) K`. This is the
factorization used from good position. The ordinary setting uses identity
twists and `z = 1`.

`ArchFactorsStatement` assumes that both groups are connected reductive
and both twists have finite geometric outer order. It asserts existence
of a twisted `LeviChart` on rational points with exactly these inclusions,
radical image and compact subgroup (`ArchRealizes`). The factorization is
an input. The closed embeddings and stability in the chart are part of
the conclusion.

## Haar normalization

Write `|x|_F = ‖x‖^[F:ℝ]`, the function `Transfer.Archimedean.absF`.
It uses the ordinary absolute value over the reals and the square of
complex modulus over the complex numbers. Let `A_m` be the differential
of `action m` on `Lie U`. For every realizing chart, the modulus of
conjugation by `j(m)` on the radical is

`δ(m) = |det A_m|_F = L.modulus m`.

For a strongly regular `p` in the Levi with `q = j(p)` strongly regular
in the ambient group, the statement gives `LeviChart.Jacobian` with

`a = |det(1 − A_p⁻¹)|_F = L.jac p`.

In particular `a` is positive. For each Levi conjugate of `p` the
commutator sends Haar measure on the radical to `a⁻¹` times that measure.
The inverse in `A_p⁻¹` comes from writing `u⁻¹ j(p) u` as `j(p)` times
the commutator. In exponential coordinates the differential of this
commutator at the identity is `1 − A_p⁻¹`. The passage from this
differential to the full measure identity uses the unipotent filtration.

## Moving discriminants

[`Transfer.Archimedean.targetRoot`](../../../Endoscopy/Transfer/ArchimedeanMatching.md)
is the positive square root of the absolute value of
`movingDet` for the actual twisted adjoint differential, computed by
taking `det(1 − Ad)` on the quotient by its kernel. In particular the
formula includes the moving directions of the torus. The stated equality
is

`targetRoot q = targetRoot p · δ(p)^{1/2} · a`.

The two extra determinant factors for opposite radical directions are
`|det(1 − A_p)|_F` and `|det(1 − A_p⁻¹)|_F`. Their product is
`δ(p) · a²`, explaining the positive half modulus in the test integral.
