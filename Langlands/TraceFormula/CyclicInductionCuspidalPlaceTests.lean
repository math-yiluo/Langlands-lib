import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Representation.Character.WeightedTest

/-! # The common cuspidal place tests for a cyclic induction comparison -/

noncomputable section

universe uF uE uW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions E n) := Submodule.addCommGroup _
private local instance (E : Type uE) [Field E] [NumberField E] (n : ℕ) :
    AddCommGroup (AutomorphicForms E n) := Submodule.addCommGroup _
private local instance {E : Type uE} [Field E] [NumberField E] {n : ℕ} {w : FinitePlace E}
    (A : LocalRealization E n w) : AddCommGroup A.Space := Submodule.addCommGroup _

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [CompactSpace (AdeleQuotient E)]
  {v : FinitePlace F} (w : FinitePlacesAbove E v) (hw : ∀ w', w' = w)
  (σ : E ≃ₐ[F] E) (l m : ℕ) (T : CuspidalOperatorRealization E m)
  (P : CuspidalSpectralPresentation.{uE,uW} T)

set_option hygiene false in
local notation "K" => FiniteCompletion F v
set_option hygiene false in
local notation "L" => FiniteCompletion E w.1
set_option hygiene false in
local notation "G" => GeneralLinear ((m + 1) * l) K
set_option hygiene false in
local notation "H" => GeneralLinear (m + 1) L
set_option hygiene false in
local notation "θ" => uniquePlaceCompletionAutEquiv w hw σ

private local instance : w.1.asIdeal.LiesOver v.asIdeal := w.2
private local instance : ValuativeRel K := FiniteCompletion.valuativeRel v
private local instance : ValuativeRel L := FiniteCompletion.valuativeRel w.1
private local instance : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField v
private local instance : IsNonarchimedeanLocalField L := FiniteCompletion.isNonarchimedeanLocalField w.1
private local instance : T2Space G := LocalFieldTopology.generalLinear_t2Space K ((m + 1) * l)
private local instance : LocallyCompactSpace G :=
  LocalFieldTopology.generalLinear_locallyCompactSpace K ((m + 1) * l)
private local instance : TotallyDisconnectedSpace G :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace K ((m + 1) * l)
private local instance : T2Space H := LocalFieldTopology.generalLinear_t2Space L (m + 1)
private local instance : LocallyCompactSpace H := LocalFieldTopology.generalLinear_locallyCompactSpace L (m + 1)
private local instance : TotallyDisconnectedSpace H :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (m + 1)
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩
private local instance : MeasurableSpace H := borel _
private local instance : BorelSpace H := ⟨rfl⟩

set_option maxHeartbeats 2600000 in
/-- At the distinguished supercuspidal place one can choose matched tests with vanishing
constant terms whose upper trace is the same nonzero number on every conjugate class. -/
def CyclicInductionCuspidalPlaceTestsStatement : Prop :=
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{uF,uE,uE} →
  IsCyclicAlgebra σ l → (P.localComponent w.1).IsSupercuspidal →
  (∀ i : ℕ, 0 < i → i < l →
    ∃ (R : CuspidalOperatorRealization E m) (Q : CuspidalSpectralPresentation.{uE,uW} R),
      T.isoClass.IsGaloisConjugate (σ ^ i) R.isoClass ∧ (Q.localComponent w.1).IsSupercuspidal ∧
      (Q.localComponent w.1).isoClass ≠ (P.localComponent w.1).isoClass) →
  ∀ (κ : Kˣ →* Circle) (b : Module.Basis (Fin l) K L) (e₀ : L),
    Continuous κ → κ.ker = LocalClassField.normSubgroup K L →
    e₀ ≠ 0 → θ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ →
    ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
      ∃ (φ : SchwartzBruhat G) (f : SchwartzBruhat H) (a : ℂ),
        HasVanishingConstantTerms (φ : G → ℂ) ∧ HasVanishingConstantTerms (f : H → ℂ) ∧
        AreKappaMatching b κ θ e₀ μG μH φ f ∧ a ≠ 0 ∧
        ∀ (j : Fin l) (R : CuspidalOperatorRealization E m)
          (Q : CuspidalSpectralPresentation.{uE,uW} R),
          T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) R.isoClass →
          (Q.localComponent w.1).IsIrreducible → ∀ hA : (Q.localComponent w.1).IsAdmissible,
          Character.distribution μH (Q.localComponent w.1).representation hA f = a

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cyclicInductionCuspidalPlaceTests : CyclicInductionCuspidalPlaceTestsStatement w hw σ l m T P := by
  intro hCusp hcyc hP hDistinct κ b e₀ hκ hker he₀ hsign μG _ μH _
  let : Module.Finite F E := hcyc.1
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let : IsModuleTopology K L := isModuleTopology_adicCompletion w
  have hgen : ∀ τ : E ≃ₐ[F] E, τ ∈ Subgroup.zpowers σ := hcyc.isGalois_and_zpowers.2
  have hlocal : IsCyclicAlgebra θ l := hcyc.2.1 ▸ isCyclicAlgebra_uniquePlace w hw σ hgen
  have hP' := (P.localComponent w.1).isSupercuspidal_iff_representation.mp hP
  have hStab := P.hasTrivialGaloisStabilizer_of_distinct_conjugates w hw σ hgen hP'.1
    (fun i hi hi' => by
      obtain ⟨R, Q, hQ, hsc, hne⟩ := hDistinct i hi (hcyc.2.1 ▸ hi')
      exact ⟨R, Q, hQ, hsc.choose, hne⟩)
  have hns (j : ℕ) (hj : 0 < j) (hj' : j < l) :
      ¬ IsSigmaStable (θ ^ j) (m + 1) (P.localComponent w.1).representation := by
    apply hStab _
    intro hjOne
    have hl := orderOf_dvd_iff_pow_eq_one.mpr hjOne
    rw [hlocal.2.2.2.1] at hl
    exact (not_le_of_gt hj') (Nat.le_of_dvd hj hl)
  obtain ⟨φ, f, a, hφ, hf, hm, ha, _, hOrb⟩ :=
    hCusp K L θ l (m + 1) hlocal (Nat.succ_pos m) κ hκ hker b e₀ he₀ hsign _
      (P.localComponent w.1).representation hP'.2 hP'.1 hns μG μH
  refine ⟨φ, f, a, hφ, hf, hm, ha, ?_⟩
  intro j R Q hQ hI hA
  have h := P.nonempty_localComponent_equiv_of_galoisConjugate w Q hw ((σ ^ (j : ℕ))⁻¹)
    hQ hP'.1 hI
  have hθ : (uniquePlaceCompletionAutEquiv w hw ((σ ^ (j : ℕ))⁻¹))⁻¹ = θ ^ (j : ℕ) := by
    simp only [map_inv, inv_inv, map_pow]
  rw [hθ] at h
  obtain ⟨e⟩ := h
  have hcomp := (isAdmissible_iff_of_equiv e).mpr hA
  exact (congrArg (fun t => t f) (Character.distribution_eq_of_equiv μH hcomp hA e)).symm.trans
    (hOrb j j.isLt hcomp)

end Langlands.TraceFormula
