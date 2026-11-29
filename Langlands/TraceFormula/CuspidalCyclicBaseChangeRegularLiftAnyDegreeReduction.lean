import Langlands.TraceFormula.CuspidalCyclicBaseChangeRegularLiftAnyDegreeReductionStatement
import Langlands.Representation.Character.ProportionalSeparation
import Langlands.BaseChange.RegularTransfer
import Langlands.BaseChange.CyclicAlgebraBaseChange

/-!
# Reduction of the regular cuspidal cyclic lift to the spectral comparison

Proof of `CuspidalCyclicBaseChangeRegularLiftAnyDegreeReductionStatement`.
-/

noncomputable section

universe u uV uW

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

local instance regularLiftReductionRationalAddCommGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance regularLiftReductionContinuousAddCommGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance regularLiftReductionSmoothAddCommGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance regularLiftReductionFormsAddCommGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance regularLiftReductionLocalSpaceAddCommGroup {F : Type u} [Field F] [NumberField F]
    {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- From `b · x = a · y` with `b ≠ 0`, `x = (a / b) · y`. -/
private theorem eq_div_mul_of_mul_eq {x y a b : ℂ} (hb : b ≠ 0) (h : b * x = a * y) :
    x = a / b * y := by
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, h]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 2000000 in
theorem cuspidalCyclicBaseChangeRegularLiftAnyDegreeReduction :
    CuspidalCyclicBaseChangeRegularLiftAnyDegreeReductionStatement.{u, uV, uW} := by
  unfold CuspidalCyclicBaseChangeRegularLiftAnyDegreeReductionStatement
  intro hE hNV
  unfold CuspidalCyclicBaseChangeRegularLiftAnyDegreeStatement
  intro K L _ _ _ _ _ _ _ σ l hcyc hinf r S D hS hD v₁ v₂ hne hv₁ hv₂ hsc₁ hsc₂
  unfold CuspidalCyclicLiftSpectralComparisonStatement at hE
  obtain ⟨k, hk, T, P, hglob, hsplit, hone⟩ :=
    hE K L σ l hcyc hinf r S D hS hD v₁ v₂ hne hv₁ hv₂ hsc₁ hsc₂
  -- The list of lifts is not empty: the character of `π_{v₁}` is not zero.
  have hk0 : k ≠ 0 := by
    rintro rfl
    letI : ValuativeRel (v₁.adicCompletion K) :=
      (CompletionPadic.topologicalData v₁).valuativeRel
    haveI : IsNonarchimedeanLocalField (v₁.adicCompletion K) :=
      (CompletionPadic.topologicalData v₁).localField
    haveI := LocalFieldTopology.generalLinear_t2Space (v₁.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v₁.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (v₁.adicCompletion K) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (v₁.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v₁.adicCompletion K)) := ⟨rfl⟩
    obtain ⟨w⟩ := finitePlacesAbove_nonempty (L := L) v₁
    obtain ⟨hπ, hT, -, b, a, ha, hid⟩ := hsplit v₁ hv₁ w
    obtain ⟨f, hf⟩ := CharacterSeparation.exists_distribution_ne_zero Measure.haar hπ (hD v₁).1
    have h := hid Measure.haar f
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact hf ((mul_eq_zero.mp h.symm).resolve_left ha)
  obtain rfl : k = 1 := by omega
  refine ⟨T 0, P 0, (hglob 0).1, (hglob 0).2.1, (hglob 0).2.2.1, ?_, ?_, (hglob 0).2.2.2⟩
  · -- Split places: proportional characters.
    intro v hv w
    letI : ValuativeRel (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (v.adicCompletion K) (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    obtain ⟨hπ, hT, hirr, b, a, ha, hid⟩ := hsplit v hv w
    exact CharacterSeparation.nonempty_equiv_of_distribution_proportional Measure.haar
      (hT 0) hπ (hirr 0) (hD v).1 (b := b 0) ha fun f => by
        simpa using hid Measure.haar f
  · -- Places with one place above: the constant is `a / b 0`.
    intro v w hw
    have hone' := hone v w hw
    dsimp only at hone'
    obtain ⟨hπ, hP, A, b, a, ha, hid⟩ := hone'
    letI : ValuativeRel (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).valuativeRel
    haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
      (CompletionPadic.topologicalData v).localField
    letI : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
      moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
    haveI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
    haveI : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
      IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
    haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (v.adicCompletion K) (r + 1)
    haveI := generalLinear_t2Space_of_finite (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L) (r + 1)
    refine ⟨hπ, hP 0, A 0, a / b 0, ?_⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
    haveI : CharZero (v.adicCompletion K) :=
      charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
    have hcycv : IsCyclicAlgebra
        (Algebra.TensorProduct.congr AlgEquiv.refl σ :
          (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K] (v.adicCompletion K ⊗[K] L)) l :=
      cyclicAlgebraBaseChange K L (v.adicCompletion K) σ l hcyc
    -- Some regular pair with norm determinants has nonzero trace, so `b 0 ≠ 0`.
    have hb : b 0 ≠ 0 := by
      intro hb0
      let μF : Measure (GeneralLinear (r + 1) (v.adicCompletion K)) := Measure.haar
      let μE : Measure (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := Measure.haar
      obtain ⟨f, hfreg, hfnorm, hfdet, hf⟩ := hNV (v.adicCompletion K)
        (v.adicCompletion K ⊗[K] L) _ l (r + 1) hcycv (Nat.succ_pos r)
        (D.localComponent v).representation hπ (hD v).1 μF
      obtain ⟨φ, hφreg, hφf⟩ :=
        (regularTransfer _ _ _ l (r + 1) hcycv μF μE).2 f hfreg hfnorm
      have h := hid μF μE φ f hφf hφreg hfreg hfdet
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hb0,
        zero_mul] at h
      exact hf ((mul_eq_zero.mp h.symm).resolve_left ha)
    refine ⟨div_ne_zero ha hb, ?_⟩
    intro μF _ μE _ φ f hφf hφreg hfreg hfdet
    have h := hid μF μE φ f hφf hφreg hfreg hfdet
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
    refine eq_div_mul_of_mul_eq hb (Eq.trans ?_ (h.trans ?_))
    · congr 2
    · congr 2

end Langlands.TraceFormula
