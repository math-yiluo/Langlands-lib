import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.CupProof
import Langlands.GaloisCohomology.Local.FiniteInvariantProof
import Langlands.GaloisCohomology.Local.TateClassProof
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.LocalUnits

/-! # Vanishing in degree two for unramified units tensored with a lattice -/

noncomputable section
universe u

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open CategoryTheory Limits Tate groupCohomology
open GaloisCohomology.Local ClassFieldTheory.Local ClassFieldTheory.Global
open NumberField IsDedekindDomain Global.CompletionPadic Global.AdelicFunctoriality
open scoped MonoidalCategory Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

/-- A retract having zero second cohomology of a module with a Tate class
still has zero second cohomology after tensoring with a free lattice. -/
theorem tensor_retract_two {G : Type u} [Group G] [Fintype G]
    {A U : Rep.{u} IntegralScalar.{u} G} (i : U ⟶ A) (r : A ⟶ U) (hir : i ≫ r = 𝟙 U)
    (a : H2 A) (ha : IsTateClass A a) (hU : IsZero (H2 U))
    (X : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} X] :
    IsZero (H2 (U ⊗ X)) := by
  have h2 : IsZero (tateCohomology U 2) :=
    hU.of_iso ((TateCohomology.isoGroupCohomology 2).app U)
  have ht : IsZero (tateCohomology (U ⊗ X) (2 + 0)) := by
    rw [ModuleCat.isZero_iff_subsingleton]
    suffices ∀ x : tateCohomology (U ⊗ X) (2 + 0), x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    let H := tateCohomologyFunctor (R := IntegralScalar.{u}) (G := G) (2 + 0)
    have hx : H.map (r ⊗ₘ 𝟙 X) (H.map (i ⊗ₘ 𝟙 X) x) = x := by
      rw [← ConcreteCategory.comp_apply, ← H.map_comp, MonoidalCategory.tensorHom_comp_tensorHom,
        hir, Category.id_comp, MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight,
        H.map_id]
      rfl
    obtain ⟨y, hy⟩ := (freeTensorCup G A X a ha 0).surjective (H.map (i ⊗ₘ 𝟙 X) x)
    rw [← hx, ← hy]
    have hz : ∀ z : tateCohomology U 2, z = 0 :=
      fun z => (ModuleCat.isZero_iff_subsingleton.mp h2).elim _ _
    unfold H tensorH2Cup
    rw [tensorCup_naturality, hz ((tateCohomologyFunctor 2).map r _), map_zero, LinearMap.zero_apply]
  rw [add_zero] at ht
  exact ht.of_iso ((TateCohomology.isoGroupCohomology 2).app (U ⊗ X)).symm

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
  [w.asIdeal.LiesOver v.asIdeal]

/-- At an unramified finite place, the tensor of valuation units with a free
lattice has zero degree-two cohomology for the completion group. -/
theorem unramified_tensor_two (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (X : Rep.{u} IntegralScalar.{u} Gal(w.adicCompletion E/v.adicCompletion F))
    [Module.Free IntegralScalar.{u} X] :
    IsZero (H2 (localUnitsRepresentation v w ⊗ X)) := by
  classical
  let : ValuativeRel (v.adicCompletion F) := (topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) := (topologicalData v).localField
  have := isGalois_adicCompletion v w
  have := FiniteExtension.local_finite v w
  let K := AlgebraicClosure (w.adicCompletion E)
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have : IsAlgClosure (v.adicCompletion F) K :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans _ (w.adicCompletion E) _⟩
  obtain ⟨a, ha, _⟩ := (finiteInvariantStatement (v.adicCompletion F) (w.adicCompletion E) K).2.2.1
  have hc := localTateClass finiteInvariantStatement (v.adicCompletion F) (w.adicCompletion E) K a ha
  obtain ⟨π, hπ1, hπ⟩ := exists_fixed_uniformizer v w he
  exact tensor_retract_two _ _ (localUnitsInclusion_comp_unitsRetraction v w hπ1 hπ)
    a hc (GaloisCohomology.isZero_H2_localUnits_of_ramificationIdx v w he) X

end Langlands.Stabilization.TwistedElliptic.Adelic
