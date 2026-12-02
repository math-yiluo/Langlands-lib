# Restriction of an induced representation along a group isomorphism

Module `Langlands.Weil.Representation.InductionTransport`, namespace
`Langlands.FiniteRepresentation`. It imports `Langlands.WeilDeligne.InductionAlong`.

## Result

`restrictInduceAlongEquiv e S ι hι ψ hψ hrange B` (a definition) is an equivalence of
representations of `Γ`

`restrict e (induce S B) ≃ induceAlong ι hι (restrict ψ B)`

for

* a group isomorphism `e : Γ ≃* D`, a subgroup `S` of finite index of `D` and a finite-dimensional
  representation `B` of `S`;
* an injective homomorphism `ι : Γ' →* Γ` whose range has finite index and is `e⁻¹(S)`
  (`hrange : ∀ γ, γ ∈ ι.range ↔ e γ ∈ S`);
* a homomorphism `ψ : Γ' →* S` lifting `e ∘ ι` (`hψ : ∀ γ, (ψ γ : D) = e (ι γ)`).

The group, coefficient and carrier universes are independent.

## Proof

Both sides are spaces of equivariant functions (Mathlib's coinduction, the Library's
`FiniteRepresentation.induce`; `induceAlong ι hι` induces from `ι.range` after restricting along
`InductionAlong.rangeInverse`). The map sends `f : D → B` to `f ∘ e : Γ → B`. For `r = ι γ'` in
the range of `ι`, `e r = ψ γ'` by `hψ`, so the `S`-equivariance of `f` gives the
`ι.range`-equivariance of `f ∘ e`. The inverse sends `g` to `g ∘ e⁻¹`: for `s ∈ S`, `e⁻¹ s` lies
in the range of `ι` by `hrange`, and `ψ` of its preimage is `s`, which gives the
`S`-equivariance. The two maps are mutually inverse, and they intertwine the right translation
actions because `e (x γ) = e x · e γ`.

## Relation to the Library

`Langlands.FiniteRepresentation.restrictInduceEquiv` (module
`Langlands.Global.Factors.RelativeWeilLocalEpsilon`) is the same construction with the subgroup
`e⁻¹(S)` given as a subgroup `S'` of `Γ` and the target `induce S' (restrict ψ B)`. The present
version gives the target in the form `induceAlong` used by
`Langlands.Henniart.Laumon.LadicSwanInductionStatement`, for the inclusion of the absolute
Galois group of an intermediate field.
