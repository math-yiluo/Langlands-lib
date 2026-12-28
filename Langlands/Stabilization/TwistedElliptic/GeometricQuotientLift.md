# Lifting over the geometric adeles

`CosetChart.presentation_lift` supplies the lifting property used by
`RationalCosetQuotient` for the connected enlargement in Labesse,
*Stable twisted trace formula, elliptic terms* (2004), §IV.2, p. 513
and §V.3, pp. 525–526. It concerns the quotient of a connected reductive
group by a closed connected reductive subgroup over a number field \(F\).

## Passage to a finite extension

`lift_geometric` treats a smooth surjective morphism \(f:X\to Y\) with
geometrically connected fibres. Here \(X\) is affine of finite type with
an \(F\)-point, and \(Y\) is separated of finite type over \(F\). Given
a point of \(Y\) over \(B=\overline F\otimes_F\mathbb A_F\), the aim is
to lift it to \(X(B)\).

The scheme \(\operatorname{Spec} B\) is the inverse limit of
\(\operatorname{Spec}\mathbb A_F\times_F\operatorname{Spec} E\) over
finite intermediate fields \(E\) of \(\overline F/F\).
`finite_value` uses `isLimitBaseChangeCone` and local finite presentation
of \(Y\) to factor the given map through one such scheme. The adelic
tensor product comparison identifies this finite stage with
\(\operatorname{Spec}\mathbb A_E\), compatibly with the map to
\(\operatorname{Spec} E\).

After base change to \(E\), the morphism retains its smoothness,
surjectivity and geometric connectedness of fibres. The rational point of
\(X\) supplies an adelic point of \(X_E\). `lift_finite` now applies
`GeometricLocalTensor.lift_adelic` to the descended adelic point of \(Y_E\)
and obtains a lift over \(\overline E\otimes_E\mathbb A_E\).
`extend_test` chooses an \(E\)-embedding of \(\overline E\) in \(\overline F\)
and uses the pullback property to transport this lift to the original
test scheme. Its projection agrees with the prescribed point by the
factorization at the finite stage.

## Application to left cosets

For \(i:I\hookrightarrow H\), pull the smooth quotient map \(H\to H/I\)
back along itself. The multiplication square identifies the pullback
with the projection \(H\times I\to H\). This projection has geometrically
connected fibres because \(I\) is connected reductive. The property
descends along the surjective quotient map. The identity of \(H\)
supplies the rational point needed in `lift_geometric`.
Precomposing with inversion and inverting the resulting lifts gives a
presentation of \(I\backslash H\) with representatives over \(B\).
