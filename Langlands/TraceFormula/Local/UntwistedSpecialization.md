# Ordinary conjugation data for the untwisted specialization

The module `Langlands.TraceFormula.Local.UntwistedSpecialization` defines the
ordinary objects to which the p-adic twisted weighted orbital integrals of the
modules `EquisingularJ` and `ArthurWeighted` reduce when the automorphism of `G`
is the identity: the ordinary orbit function, the adjoint action and the
ordinary discriminant factor. The module
`UntwistedSpecializationStatement` states the specialization itself.

## Definitions

All in the namespace `Langlands.TraceFormula.Local`.

- `conjugationOrbit y h f`, for a group `Γ`, an element `y`, a subgroup `H` with
  a proof `h : H ≤ Subgroup.centralizer {y}` and a function `f : Γ → ℂ`, is the
  function `H x ↦ f(x⁻¹ y x)` on the left coset space `H \ Γ`
  (`QuotientIntegration.LeftQuotient H`). It is well defined because every
  element of `H` commutes with `y`: `(c x)⁻¹ y (c x) = x⁻¹ y x` for `c ∈ H`.
  The construction is `QuotientIntegration.descend`.
- `ordinaryAdjoint y`, for an affine group scheme `G` over a field `F` and a
  rational point `y`, is `Ad(y)`: the differential at the identity
  (`Lie.targetMapLinear`) of the inner automorphism `G.innerIso y`,
  `x ↦ y x y⁻¹`, as an `F`-linear endomorphism of the Lie algebra
  `lieKernel G F`.
- For `G` affine and locally of finite type over a nonarchimedean local
  field `F`, `ordinarySqrtDiscriminant y` is
  `sqrtMovingDet (ordinaryAdjoint y)`. It takes the nonnegative real square
  root, viewed in `ℂ`, of the
  normalized absolute value of `det(1 - Ad(y))` on the quotient of the Lie
  algebra by the kernel of `1 - Ad(y)` (`movingDet`). For semisimple `y` whose
  kernel of `1 - Ad(y)` is the Lie algebra of the centralizer of `y`, this is
  `|D^G(y)|_F^{1/2}` with `D^G(y) = det(1 - Ad(y))_{𝔤/𝔤_y}` in `F`.
  This file does not prove the kernel identification.
- `rationalTwist_refl_centralizer_le y` (a lemma, proved in the module): for the
  identity automorphism `Iso.refl G`, the twisted centralizer
  `(rationalTwist (Iso.refl G)).centralizer y` lies in
  `Subgroup.centralizer {y}`. Its proof unfolds twisted conjugation
  `x⁻¹ y θ(x)` at `θ = 1` to `x⁻¹ y x` and uses `x⁻¹ y x = y ⇒ y x = x y`.

## Relation to the twisted objects

The twisted discriminant factor `sqrtDiscriminant θ y` of the Library is
`sqrtMovingDet (adjointDifferential θ y)`, with `adjointDifferential θ y` the
differential of `adjointAt θ y`, `x ↦ y θ(x) y⁻¹`. At `θ = 1` this is the
differential of the inner automorphism of `y`, which is `ordinaryAdjoint y`; and
the twisted orbit function `weightedOrbit (rationalTwist θ) y h ω f`,
`H x ↦ ω(x) f(x⁻¹ y θ(x))`, at `θ = 1` and `ω = 1` is `conjugationOrbit y h' f`.
`UntwistedSpecializationStatement` states the consequences of these
identifications (`sqrtDiscriminant (Iso.refl G) = ordinarySqrtDiscriminant`
and the forms of `equisingularJ` and `arthurWeightedJ` at `θ = 1`, `ω = 1`) and
does not prove them; this module proves none of them either.

## Mathematical origin

For the identity automorphism the twisted space `G̃` of Mœglin–Waldspurger
(*Stabilisation de la formule des traces tordue*, vol. 1, chapter I) is `G`
acting on itself by conjugation. For semisimple `γ`, MW I.2.4 (printed p. 34)
includes the normalized absolute value in the discriminant itself, so that
`D^{G̃}(γ) = |det(1 - Ad(γ))_{𝔤/𝔤_γ}|_F = |D^G(γ)|_F` in the notation
above. Thus the integral uses the square root of this real discriminant.

The definitions follow the real analogues `ordinaryAdjoint`,
`ordinaryDiscriminantRoot` and `ordinaryOrbit` of the module
`Langlands.Stabilization.Local.WeightedReal.OrdinarySpecialization`, with the
real absolute value replaced by the normalized absolute value of the local
field and without passing to the semisimple part of the operator: in the
p-adic integrals the discriminant is evaluated at the semisimple part of the
point (MW I.2.4, printed p. 34).
