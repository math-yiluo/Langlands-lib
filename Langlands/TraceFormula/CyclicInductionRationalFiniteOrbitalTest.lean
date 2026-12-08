import Langlands.BaseChange.CyclicInductionFinitePlaceRegularTransfer
import Langlands.BaseChange.RegularWeightedOrbitalNonvanishingTest
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.TraceFormula.CyclicInductionFullMatching

/-! # Finite-place transfer with a prescribed nonzero rational orbital integral -/

noncomputable section

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open Langlands.Global.AdelicFunctoriality.FiniteExtension Langlands.HarmonicAnalysis
open Langlands.JacquetLanglands Langlands.QuotientIntegration
open scoped TensorProduct FiniteExtension PlaceCompletion

universe u

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section FinitePlace

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {m l : ℕ}

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local determinant weight annihilates the image of the completed
upper group under restriction of scalars. -/
theorem cyclicInductionPlaceCharacter_restriction_det
    (b : Module.Basis (Fin l) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχnorm : χ.HasNormKernel L) (σ : L ≃ₐ[K] L) (hσ : IsCyclicAlgebra σ l)
    (v : Langlands.Global.FinitePlace K) (hm : 0 < m)
    (y : GeneralLinear m (LocalBaseChangeAlgebra K L (.inr v))) :
    cyclicInductionPlaceCharacter χ hχ (.inr v)
      (GeneralLinear.determinant (algebraRestrictionEmbedding (localBasis K L b (.inr v)) m y)) =
      1 := by
  classical
  obtain ⟨w, p, q, τ, c, hl, hτ, _, _, _, _, _⟩ :=
    exists_localCyclicProductCoordinates K L v σ l hσ
  subst hl
  let F := v.adicCompletion K
  let A := LocalBaseChangeAlgebra K L (.inr v)
  let D := w.1.adicCompletion L
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  let : Algebra F D := (FiniteExtension.completionMap v w.1).toAlgebra
  let : FiniteDimensional F D := hτ.1
  let : Algebra F A := LocalBaseChangeAlgebra.algebra K L (.inr v)
  let κ := cyclicInductionPlaceCharacter χ hχ (.inr v)
  obtain ⟨hgal, hgen⟩ := hσ.isGalois_and_zpowers
  let : IsGalois K L := hgal
  let : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨σ, eq_top_iff.mpr (fun g _ => hgen g)⟩
  have hκ : κ.ker = LocalClassField.normSubgroup F D := by
    ext a
    have hn := SetLike.ext_iff.mp
      (HeckeCharacter.finiteComponent_ker_eq_localNorm v w.1 hχnorm) a
    have ha : Circle.toUnits (κ a) = χ.finiteComponent v a := Units.ext rfl
    have hinj : Function.Injective Circle.toUnits := fun _ _ h =>
      Circle.coe_injective (congrArg Units.val h)
    change κ a = 1 ↔ _
    rw [← hinj.eq_iff, ha, map_one]
    exact hn
  let b' : Module.Basis (Fin q) F D := (Module.finBasis F D).reindex (finCongr hτ.2.1)
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_composite hm c
    (localBasis K L b (.inr v)) b' (Nat.mul_assoc m (p + 1) q)
  let z := (cyclicInductionSplitBlockShape m (p + 1) hm).leviEmbedding D
    (compositeBlockEquiv hm c y)
  let t := restrictionEmbedding b' (m * (p + 1)) z
  have hdet :
      GeneralLinear.determinant (R := F)
        (algebraRestrictionEmbedding (localBasis K L b (.inr v)) m y) =
        GeneralLinear.determinant t := by
    have heq : (algebraRestrictionEmbedding (localBasis K L b (.inr v)) m y :
        GeneralLinear (m * ((p + 1) * q)) F) =
        x * GeneralLinear.reindex (finCongr (Nat.mul_assoc m (p + 1) q)) t * x⁻¹ := hx y
    calc
      _ = GeneralLinear.determinant (x * GeneralLinear.reindex
            (finCongr (Nat.mul_assoc m (p + 1) q)) t * x⁻¹) :=
        congrArg GeneralLinear.determinant heq
      _ = GeneralLinear.determinant t := by
        rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinear.determinant x), mul_assoc,
          mul_inv_cancel, mul_one]
        exact Units.ext (Matrix.det_reindex_self (finCongr (Nat.mul_assoc m (p + 1) q)) t.val)
  change κ (GeneralLinear.determinant (R := F)
    (algebraRestrictionEmbedding (localBasis K L b (.inr v)) m y)) = 1
  rw [hdet]
  change GeneralLinear.determinant t ∈ κ.ker
  rw [hκ, determinant_restrictionEmbedding]
  exact ⟨GeneralLinear.determinant z, rfl⟩

end FinitePlace

set_option maxHeartbeats 1600000 in
/-- Every finite localization of a rational point with regular restriction
admits matching tests with nonzero upper orbital integral for all compatible
upper orbital measures. The lower test is regularly supported. -/
def CyclicInductionRationalFiniteOrbitalTestStatement : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (v : Langlands.Global.FinitePlace K)
    (m l : ℕ), 0 < m →
    ∀ (b : Module.Basis (Fin l) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary),
    χ.HasNormKernel L →
    ∀ (σ : L ≃ₐ[K] L), IsCyclicAlgebra σ l →
    ∀ (e₀ : L), e₀ ≠ 0 → σ e₀ = (-1) ^ (m * (l - 1)) * e₀ →
    ∀ (r : GeneralLinear m L), IsRegularSemisimple (restrictionEmbedding b m r) →
    let F := placeCompletion K (.inr v)
    let A := LocalBaseChangeAlgebra K L (.inr v)
    let ι := algebraRestrictionEmbedding (localBasis K L b (.inr v)) m
    let γ := localRational K L m (.inr v) r
    let T := twistedCentralizer (MonoidHom.id (GeneralLinear m A)) γ
    letI : MeasurableSpace (GeneralLinear (m * l) F) := borel _
    haveI : BorelSpace (GeneralLinear (m * l) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear m A) := borel _
    haveI : BorelSpace (GeneralLinear m A) := ⟨rfl⟩
    ∀ (μG : Measure (GeneralLinear (m * l) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m A)) [μH.IsHaarMeasure],
      μH (localUnitSet K L m (.inr v)) = 1 →
      ∃ (φ : SchwartzBruhat (GeneralLinear (m * l) F)) (f : SchwartzBruhat (GeneralLinear m A)),
        IsRegularSupported ⇑φ ∧
        AreWeightedTransferMatching ι
          ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
          (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) μG μH ⇑φ ⇑f ∧
        ∀ (μT : Measure T) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
          (ν : Measure (LeftQuotient T)),
          IsCompatible T μH μT ν → orbitalIntegral γ ν ⇑f ≠ 0

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Use the centralizer isomorphism to transport the upper Haar measure
to the lower centralizer and apply transfer to a nonzero weighted orbital
integral. The global product formula makes the local factor nonzero. -/
theorem cyclicInductionRationalFiniteOrbitalTest :
    CyclicInductionRationalFiniteOrbitalTestStatement.{u} := by
  classical
  intro K L _ _ _ _ _ _ v m l hm b χ hχ hχnorm σ hσ e₀ he₀ hEig r hr
  dsimp only
  let F := v.adicCompletion K
  let A := LocalBaseChangeAlgebra K L (.inr v)
  let ι : GeneralLinear m A →* GeneralLinear (m * l) F :=
    algebraRestrictionEmbedding (localBasis K L b (.inr v)) m
  let γ := localRational K L m (.inr v) r
  let δ := ι γ
  let Δ := cyclicInductionPlaceFactor (m := m) b χ hχ σ e₀ (.inr v)
  let ω : GeneralLinear (m * l) F →* Circle :=
    (cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant
  let : ValuativeRel F := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField F := (CompletionPadic.topologicalData v).localField
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
  let : MeasurableSpace (GeneralLinear (m * l) F) := borel _
  let : MeasurableSpace (GeneralLinear m A) := borel _
  have : BorelSpace (GeneralLinear (m * l) F) := ⟨rfl⟩
  have : BorelSpace (GeneralLinear m A) := ⟨rfl⟩
  intro μG₀ hμG₀ μH _ hμH
  let μG : Measure (GeneralLinear (m * l) F) := μG₀
  have : μG.IsHaarMeasure := hμG₀
  have hω : IsLocallyConstant fun x => (ω x : ℂ) :=
    (hχnorm.hasFiniteOrder.isLocallyConstant_pullback
      ((finiteClassInclusion K v).continuous.comp GeneralLinear.determinantContinuous.continuous)).comp
        (fun z : ℂˣ => (z : ℂ))
  have hδ : IsRegularSemisimple δ := by
    have h := isRegularSemisimple_map_restrictionEmbedding b r hr (.inr v)
    rw [← algebraRestrictionEmbedding_localRational] at h
    exact h
  let T := twistedCentralizer (MonoidHom.id (GeneralLinear m A)) γ
  let eT : T ≃ₜ* glCentralizer δ := localInductionCentralizerEquiv r hr
  have hωδ : ∀ t ∈ glCentralizer δ, ω t = 1 := by
    intro t ht
    obtain ⟨z, hz⟩ := eT.surjective ⟨t, ht⟩
    have ht' : ι z.val = t := congrArg Subtype.val hz
    exact (congrArg ω ht').symm.trans
      (cyclicInductionPlaceCharacter_restriction_det b χ hχ hχnorm σ hσ v hm z.val)
  obtain ⟨φ, hφ, U, _, hU, hUorb⟩ :=
    regularWeightedOrbitalNonvanishingTest F (m * l) ω hω δ hδ hωδ μG
  obtain ⟨f, hf⟩ := cyclicInductionFinitePlaceRegularTransfer K L v m l hm
    b χ hχ hχnorm σ hσ e₀ he₀ hEig μG μH hμH φ hφ
  refine ⟨φ, f, hφ, hf, ?_⟩
  let FΔ (i : Place K) := cyclicInductionPlaceFactor b χ hχ σ e₀ i
    (cyclicInductionTensorMap (placeCompletion K i) m r)
  have hprod : FΔ.HasFiniteMulSupport ∧ (∏ᶠ i, FΔ i) = 1 :=
    cyclicInductionAlgebraFactorProduct K L l m b χ hχ σ hσ e₀ he₀ hEig r hr
  have hΔ : Δ γ ≠ 0 := by
    intro hzero
    have hzero' : FΔ (.inr v) = 0 := hzero
    have hv : (.inr v : Place K) ∈ hprod.1.toFinset :=
      hprod.1.mem_toFinset.mpr (by simp [Function.mem_mulSupport, hzero'])
    have hz : (∏ i ∈ hprod.1.toFinset, FΔ i) = 0 :=
      Finset.prod_eq_zero hv hzero'
    have heq := hprod.2
    rw [finprod_eq_prod_of_mulSupport_subset FΔ (fun i hi => hprod.1.mem_toFinset.mpr hi), hz] at heq
    exact zero_ne_one heq
  have := generalLinear_isMulRightInvariant F (m * l) μG
  have hclosed : IsClosed (glCentralizer δ : Set (GeneralLinear (m * l) F)) := by
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace (glCentralizer δ) := hclosed.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer δ) :=
    inferInstanceAs (SecondCountableTopology ↥(glCentralizer δ : Set (GeneralLinear (m * l) F)))
  intro μT _ _ ν hν
  let μT' := μT.map eT
  have : μT'.IsHaarMeasure := eT.isHaarMeasure_map μT
  have : μT'.IsMulRightInvariant := isMulRightInvariant_map eT μT
  have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
  have : μT'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT'
  obtain ⟨ν', hν'⟩ := compatibleMeasureExists (glCentralizer δ) hclosed μG μT'
  have hT : μT.map (fun t : T => ι t.val) = μT'.map Subtype.val := by
    change μT.map (Subtype.val ∘ eT) = (μT.map eT).map Subtype.val
    exact (Measure.map_map measurable_subtype_coe (map_continuous eT).measurable).symm
  obtain ⟨hωδ', hne⟩ := (hUorb δ hU).2
  have hmatch := hf γ hδ μT μT' ν ν' hν hν' hT
  change Δ γ * (if h : ∀ c ∈ glCentralizer δ, ω c = 1 then
    weightedOrbitalIntegral ω δ h ν' ⇑φ else 0) = orbitalIntegral γ ν ⇑f at hmatch
  rw [dite_eq_left hωδ'] at hmatch
  exact hmatch ▸ mul_ne_zero hΔ (hne μG μT' ν' hν')

end Langlands.TraceFormula
