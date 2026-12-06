import Langlands.Automorphic.AssociatedAdditiveInputs
import Langlands.Automorphic.CuspidalUnitaryForm
import Langlands.Automorphic.CuspidalWhittaker.LocalFunctional
import Langlands.Automorphic.OperatorLocalUnitaryForm
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.BaseChange.CyclicInductionGaloisTraceInvariance
import Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement
import Langlands.BaseChange.CyclicInductionLeviLift
import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Representation.Character.WeightedTest

/-! # Nonvanishing matched tests at an auxiliary nonsplit place -/

noncomputable section

universe uF uE uW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000

open MeasureTheory
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.Global.HeckeFunctionalEquation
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

set_option maxHeartbeats 3200000 in
/-- The nonvanishing lift premise supplies a regular matched test pair of common nonzero
upper trace on the cuspidal Galois orbit at every unique finite place. -/
def CyclicInductionNonsplitPlaceTestsStatement : Prop :=
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{uF,uE,uF,uE} →
  IsCyclicAlgebra σ l → HasUnitaryCentralCharacter T →
  (P.localComponent w.1).IsIrreducible → ∀ hA : (P.localComponent w.1).IsAdmissible,
  ∀ (κ : Kˣ →* Circle) (b : Module.Basis (Fin l) K L) (e₀ : L),
    Continuous κ → κ.ker = LocalClassField.normSubgroup K L →
    e₀ ≠ 0 → θ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ →
    ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
      ∃ (φ : SchwartzBruhat G) (f : SchwartzBruhat H) (a : ℂ),
        IsRegularSupported φ ∧ (∀ y : H, f y ≠ 0 → IsRegularSemisimple (restrictionEmbedding b (m + 1) y)) ∧
        AreKappaMatching b κ θ e₀ μG μH φ f ∧
        a ≠ 0 ∧ Character.distribution μH (P.localComponent w.1).representation hA f = a ∧
        ∀ (j : Fin l) (R : CuspidalOperatorRealization E m)
          (Q : CuspidalSpectralPresentation.{uE,uW} R),
          T.isoClass.IsGaloisConjugate ((σ ^ (j : ℕ))⁻¹) R.isoClass →
          (Q.localComponent w.1).IsIrreducible → ∀ hA' : (Q.localComponent w.1).IsAdmissible,
          Character.distribution μH (Q.localComponent w.1).representation hA' f = a

set_option maxHeartbeats 14500000 in
set_option synthInstance.maxHeartbeats 600000 in
theorem cyclicInductionNonsplitPlaceTests : CyclicInductionNonsplitPlaceTestsStatement w hw σ l m T P := by
  intro hLift hcyc hU hI hA κ b e₀ hκ hker he₀ hsign μG _ μH _
  let : Module.Finite F E := hcyc.1
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let : IsModuleTopology K L := isModuleTopology_adicCompletion w
  have hlocal : IsCyclicAlgebra θ l := hcyc.2.1 ▸ isCyclicAlgebra_uniquePlace w hw σ
    hcyc.isGalois_and_zpowers.2
  let π := (P.localComponent w.1).representation
  have hπU : IsUnitarizable π :=
    ((T.isUnitarizable_of_hasUnitaryCentralCharacter hU).localRestriction w.1).of_injective
      (T.realization.localSubspaceInclusion w.1 _ (P.localComponent_le_full w.1))
      (T.realization.localSubspaceInclusion_injective w.1 _ (P.localComponent_le_full w.1))
  let ψ : UnitaryAdditiveCharacter L :=
    { toAddChar := finiteAdditiveRestriction (standardGlobalAdditiveCharacter E) w.1
      continuous_toFun := continuous_finiteAdditiveRestriction (standardGlobalAdditiveCharacter E) w.1
      nontrivial := finiteAdditiveRestriction_standardGlobalAdditiveCharacter_ne_one E w.1 }
  have hπG : Whittaker.IsGeneric ψ m π := by
    obtain ⟨ℓ, hℓ, hEq⟩ := CuspidalWhittaker.exists_localWhittakerFunctional (P.localComponent w.1)
      (P.localComponent_isCuspidal w.1) (P.localComponent_ne_bot w.1)
    refine ⟨hI, hA, ⟨⟨ℓ, fun u x => ?_⟩, hℓ⟩⟩
    change ℓ (π u.val x) = (ψ (∑ i : Fin m, u.val i.castSucc i.succ) : ℂ) * ℓ x
    change _ = (finiteAdditiveRestriction (standardGlobalAdditiveCharacter E) w.1 _ : ℂ) * ℓ x
    rw [finiteAdditiveRestriction_standardGlobalAdditiveCharacter]
    exact hEq u x
  have hReindex : (GeneralLinear.reindex (R := L) (finCongr (rfl : m + 1 = m + 1))).toMonoidHom =
      MonoidHom.id H := by
    ext x i j
    rfl
  obtain ⟨V, _, _, ρ, hρ, A, c, hL, hNZ⟩ := hLift K L θ l (m + 1) hlocal (Nat.succ_pos m)
    κ hκ hker b e₀ he₀ hsign _ π hA hπU ⟨m, rfl, ψ, by rwa [hReindex, MonoidHom.comp_id]⟩
  obtain ⟨φ, hφ, hφNZ⟩ := hNZ μG
  obtain ⟨f, hf, hmatch⟩ := (cyclicInductionRegularTransfer K L θ l (m + 1) hlocal
    κ hker b e₀ he₀ hsign μG μH).1 φ hφ
  let a := Character.distribution μH π hA f
  refine ⟨φ, f, a, hφ, hf, hmatch, ?_, rfl, ?_⟩
  · intro ha
    have h := hL.trace_eq μG μH φ f hφ hf hmatch
    change _ = c * a at h
    rw [ha, mul_zero] at h
    exact hφNZ h
  · intro j R Q hQ hQI hQA
    have h := P.nonempty_localComponent_equiv_of_galoisConjugate w Q hw ((σ ^ (j : ℕ))⁻¹) hQ hI hQI
    have hθ : (uniquePlaceCompletionAutEquiv w hw ((σ ^ (j : ℕ))⁻¹))⁻¹ = θ ^ (j : ℕ) := by
      simp only [map_inv, inv_inv, map_pow]
    rw [hθ] at h
    obtain ⟨e⟩ := h
    have hcomp := (isAdmissible_iff_of_equiv e).mpr hQA
    have hsame := cyclicInductionGaloisTraceInvariance K L θ l (m + 1) hlocal (Nat.succ_pos m)
      κ hκ hker b e₀ he₀ hsign _ π hI hA μG μH φ f hf hmatch j hcomp
    exact (congrArg (fun t => t f) (Character.distribution_eq_of_equiv μH hcomp hQA e)).symm.trans hsame

end Langlands.TraceFormula
