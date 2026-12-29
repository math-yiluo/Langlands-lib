# Haar and discriminant factors of a twisted Levi over the reals or complexes

`archFactors` proves [ArchFactorsStatement](Archimedean.md) for an arbitrary
`RCLike` field $F$. The [chart construction](ArchChart.md) uses the compact
subgroup and factorization in `ArchLevi`. The remaining assertions apply to
every chart `P` satisfying `ArchRealizes L P`.

## The two changes of variables

Fix any Levi point $y$. `ArchLevi.radicalEquiv` identifies the rational points
of the algebraic radical with `P.U` by the prescribed equality of subgroups.
Write $\varphi_y$ for `P.adU y`. Since `P.j = L.j`, the action square
identifies $\varphi_y$ with `L.action y` on points. In [unipotent exponential coordinates](../../../GroupScheme/Unipotent/ExponentialCoordinates.md),
the action and its inverse become the Lie differential $A_y$ and $A_y^{-1}$
up to linear change of basis. The group product has additive increments on
the successive filtration quotients, and inversion is negation.

In `arch_change` the [filtered Haar calculation](ArchFiltered.md) therefore
applies to a Haar measure $\nu$ on `P.U`. It gives

$$
 (\varphi_y)_*\nu=|\det A_y|_F^{-1}\nu,\qquad
 |x|_F=\lVert x\rVert^{[F:\mathbb R]}.
$$

Comparing this with the defining pushforward formula for `mulEquivHaarChar`
by `ParabolicChart.scale_unique` gives `P.modulus y = L.modulus y`. This
step needs no regularity of $y$.

For compatible regular points $p,q$ with $j(p)=q$, the
[discriminant calculation](ArchDiscriminant.md) proves that $A_p$ fixes
only zero. Thus the same Haar calculation gives a positive number
$a=|\det(1-A_p^{-1})|_F$ and the pushforward formula

$$
 (u\mapsto \varphi_p^{-1}(u^{-1})u)_*\nu=a^{-1}\nu.
$$

## Conjugates and the normalization identity

For $m$ in the Levi group, `exists_adU_intertwiner` composes $\varphi_p^{-1}$
with $\varphi_{m^{-1}p}$. This automorphism of the radical is conjugation by
$i(m)^{-1}$ and intertwines the actions at $p$ and its twisted conjugate
$m^{-1}pm$, hence also the two commutators. The lemmas `conjugate_scale` and `change_haar` from
[ParabolicJacobian](../../../Endoscopy/SimultaneousTransfer/ParabolicJacobian.md)
extend the pushforward formula to every Levi conjugate and every Haar
normalization. This proves `P.Jacobian p.val (L.jac p.val)`.

Finally `ArchLevi.discriminant` gives the required equality

$$
 \operatorname{targetRoot}(q)=\operatorname{targetRoot}(p)\,
 |\det A_p|_F^{1/2}\,a.
$$
