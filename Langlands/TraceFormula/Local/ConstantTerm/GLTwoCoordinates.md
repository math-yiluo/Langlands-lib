# The upper root coordinate of GL₂

This is the explicit calculation behind `GLTwoStatement`. It specializes the
normalized constant term to the diagonal torus, with the Haar convention of
`GLTwo`. For a diagonal pair \(t=(a,b)\), write \(u(x)\) for the upper
unipotent matrix with off-diagonal entry \(x\).

The identity \(u(x+y)=u(x)u(y)\) follows from
[`SplitMatrix.unip_add`](../../../Endoscopy/LieKernel/SplitMatrixTopology.md)
since both coordinates give the same matrix and inverse. Reading the upper
right entry gives the continuous inverse in `coordinateHomeo`. Writing
\(d=\operatorname{diag}(a,b)\), the two maps in `ad_coordinate` and
`commutator_coordinate` satisfy
\[
 d u(x)d^{-1}=u((a/b)x),\qquad
 d^{-1}u(x)^{-1}d u(x)=u((1-b/a)x).
\]
The second multiplier is a unit when \(a\ne b\). Conjugating \(t\) by
any element of the Levi leaves \(t\) fixed, so this calculation handles
every conjugate required by `LeviChart.Jacobian`.

`coordinate_haar` transports additive Haar measure by the coordinate
homeomorphism. `coordinate_map` computes the pushforward by a map \(g\)
acting as multiplication by a unit \(c\) in this coordinate. The preimage
of \(S\subseteq F\) under multiplication by \(c\) is \(c^{-1}S\). Thus
\(g_*(u_*dx)=|c|^{-1}u_*dx\), and Haar uniqueness extends this to every
Haar measure on the radical. For the adjoint action, comparison with
`mulEquivHaarChar_smul_map` and cancellation by `haar_smul_cancel` yield
the modulus \(|a/b|\). For the commutator, the pushforward formula and
positivity give the Jacobian \(|1-b/a|\) directly. Multiplicativity and
\((a/b)(1-b/a)^2=(a-b)^2/(ab)\) identify the product of the square root
of the modulus and the Jacobian with the square root of the absolute
discriminant. The scalar in `discriminant_eq` differs by a sign from
\((1-a/b)(1-b/a)\), which gives the same absolute value.

For `integral_eq`, the uniqueness clause of `iwasawaMeasure` identifies
`radicalMeasure dg dm` with the supplied compatible product measure.
`Measure.map_prod_map` writes this as the image of \(dx\times dk\) by
\((x,k)\mapsto (u(x),k)\). Applying `integral_map_equiv` and `modulus_eq`
gives the integral over the field and the compact subgroup, retaining
the character on the compact factor.
