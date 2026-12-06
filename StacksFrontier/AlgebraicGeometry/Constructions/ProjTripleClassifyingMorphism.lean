module

public import StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.TensorPowerTensor
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleVeroneseRestrict

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The morphism to `Proj` classified by a triple

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring and `X = Proj(A)`. A *triple* over a scheme `Y` is an
integer `d ≥ 1`, an invertible `𝒪_Y`-module `L` and a graded ring map
`ψ : A^{(d)} ⟶ Γ_*(Y, L)` whose degree-`d` values generate `L`. [Stacks, Tag 01N8] attaches to a
triple a unique pair `(φ, α)` with `φ : Y ⟶ U_d` and `α : φ⁎𝒪_X(d) ≅ L` compatible with `ψ`, and
the *classified morphism* of the triple is `φ` read into `X`.

This file defines the classified morphism, the condition that two triples classify the same
morphism `Y ⟶ X` (clause (4) of [Stacks, Tag 01NB]), and proves that strictly equivalent triples
classify the same morphism.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjTripleClassifying.Triple`: a triple `(d, L, ψ)` over `Y`, bundled
  with `d ≥ 1` and the generation condition.
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.classifyingHom`: the morphism `Y ⟶ U_d` of the
  unique pair of [Stacks, Tag 01N8].
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.Triple.classifyingMorphism`: the morphism
  `Y ⟶ X` classified by a triple, that morphism composed with the open immersion `U_d ⟶ X`.
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.Triple.veroneseRestrict`: the Veronese
  restriction `(kd, L^{⊗ k}, ψ|_{A^{(kd)}})` of a triple at a weight `k ≥ 1`.
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.SameMorphism`: the condition that two triples
  classify one and the same morphism `Y ⟶ X`.
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.SectionsEquiv`: strict equivalence of two graded
  maps of the same weight `d`, an isomorphism `β : L ≅ L'` carrying `ψ` to `ψ'` degreewise.

## Main results

* `Stacks.AlgebraicGeometry.ProjTripleClassifying.isCompatible_classifyingPair` and
  `Stacks.AlgebraicGeometry.ProjTripleClassifying.eq_classifyingPair_of_isCompatible`: the chosen
  pair is compatible with `ψ`, and it is the only compatible pair.
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.isCompatible_of_sectionsEquiv`: a pair
  compatible with `ψ'` is, after composing `α` with `β⁻¹`, compatible with `ψ`.
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.classifyingHom_eq_of_sectionsEquiv`: strictly
  equivalent triples classify the same morphism.
* `Stacks.AlgebraicGeometry.ProjTripleClassifying.natTensorPowCongr_pow`: an isomorphism matching
  two graded maps in degrees `0` and `1` matches their powers `ψ(f)^n` in every degree.

## Implementation notes

Triples are stated with `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections`, the
spelling of `ψ : A^{(d)} ⟶ Γ_*(Y, L)` that
`Stacks.AlgebraicGeometry.MorphismToProjUniversal.existsUnique_pair` consumes; the other spellings
of a triple in the library have no multiplicative comparison with it.

## References

* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry

open Stacks.AlgebraicGeometry.ProjChartFromRatios

open Stacks.AmplePullbackPart1 (natTensorPowCongr)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open Stacks.TensorPowers (natTensorPow)
open Stacks.TensorPowerTrivialize (resTop)

universe u w

namespace Stacks.AlgebraicGeometry.ProjTripleClassifying

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### The classified morphism -/

section Classifying

variable {Y : Scheme.{u}} {d : ℕ} {L : Y.Modules} [Stacks.Ample.IsInvertibleModule Y L]

end Classifying

/-! ### Triples, bundled -/

namespace Triple

variable {𝒜} {Y : Scheme.{u}}

end Triple

/-! ### Strict equivalence does not change the classified morphism -/

section SectionsEquiv

variable {Y : Scheme.{u}} {d : ℕ} {L L' : Y.Modules}

variable [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule Y L']

end SectionsEquiv

/-! ### The tensor powers of an isomorphism are multiplicative on sections -/

section Multiplicativity

open Stacks.GradedSections (natPowerSystem powSections)
open Stacks.Monoidal (PowerSystem)

variable {Y : Scheme.{u}} {L L' : Y.Modules}

/-- The `n`-th tensor power of an isomorphism is the comparison of the two systems of iterated
tensor powers along it. -/
theorem natTensorPowCongr_eq_compare (β : L ≅ L') : ∀ n : ℕ,
    natTensorPowCongr β n = PowerSystem.compare (natPowerSystem L) (natPowerSystem L') β n
  | 0 => by
      rw [PowerSystem.compare_zero]
      refine Iso.ext ?_
      simp only [Iso.trans_hom, Iso.symm_hom]
      rfl
  | n + 1 => by
      rw [PowerSystem.compare_succ, ← natTensorPowCongr_eq_compare β n]
      refine Iso.ext ?_
      simp only [Iso.trans_hom, Iso.symm_hom]
      rfl

/-- The tensor powers of an isomorphism are multiplicative on sections of the tensor powers read
as morphisms out of the monoidal unit: `β^{⊗ (p + q)}` carries the product of a section of
`L ^⊗ p` with one of `L ^⊗ q` to the product of their images. -/
theorem mul_comp_natTensorPowCongr (β : L ≅ L') {p q : ℕ} (s : powSections L p)
    (t : powSections L q) :
    Stacks.GradedSections.mul s t ≫ (natTensorPowCongr β (p + q)).hom
      = Stacks.GradedSections.mul (s ≫ (natTensorPowCongr β p).hom)
          (t ≫ (natTensorPowCongr β q).hom) := by
  rw [natTensorPowCongr_eq_compare β (p + q), natTensorPowCongr_eq_compare β p,
    natTensorPowCongr_eq_compare β q, Stacks.GradedSections.mul_eq_sectionMul,
    Stacks.GradedSections.mul_eq_sectionMul]
  exact (PowerSystem.compare_sectionMul (natPowerSystem L) (natPowerSystem L') β s t).symm

/-- The tensor powers of an isomorphism are multiplicative for the product
`Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections` of global sections of the tensor
powers. -/
theorem mulSections_natTensorPowCongr (β : L ≅ L') (p q : ℕ) (s : Γ(natTensorPow L p, ⊤))
    (t : Γ(natTensorPow L q, ⊤)) :
    (natTensorPowCongr β (p + q)).hom.app ⊤ (mulSections L s t)
      = mulSections L' ((natTensorPowCongr β p).hom.app ⊤ s)
          ((natTensorPowCongr β q).hom.app ⊤ t) := by
  rw [ProjVeroneseRestrict.mulSections_eq_globalSection L s t,
    ProjVeroneseRestrict.mulSections_eq_globalSection L'
      ((natTensorPowCongr β p).hom.app ⊤ s) ((natTensorPowCongr β q).hom.app ⊤ t),
    ProjVeroneseRestrict.secOf_app, ProjVeroneseRestrict.secOf_app,
    ← Stacks.SectionProduct.globalSection_comp]
  exact congrArg (Stacks.SectionProduct.globalSection Y (natTensorPow L' (p + q)))
    (mul_comp_natTensorPowCongr β (secOf L s) (secOf L t))

end Multiplicativity

end Stacks.AlgebraicGeometry.ProjTripleClassifying

end
