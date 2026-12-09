import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesReductionStatement
import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement
import Langlands.Automorphic.SupercuspidalComponentRepresentation
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.Representation.CuspidalSupport.GroupTransport

/-!
# The reduction statement from the trace identity at the second non-split place

The trace identity at `v₁` (`CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement`) and
the elliptic test functions at `v₁` (`CyclicInductionSupercuspidalEllipticTestStatement`) give a
cuspidal representation over `F` weakly induced from `T`. On the elliptic test pair the right
side of the trace identity is `a₀ · l · a ≠ 0`, so the family of cuspidal representations
contains a member. This adapts the elliptic-test nonvanishing argument of Henniart and Herb
(1995), §8.12, printed p. 178, to the finite spectral sum for the fixed class.
See the paired Markdown.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open Langlands.Automorphic.CuspidalOperatorRealization
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

local instance inductionReductionRationalAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionReductionContinuousAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionReductionSmoothAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionReductionFormsAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance inductionReductionLocalSpaceAddCommGroup {F : Type*} [Field F]
    [NumberField F] {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 1000000 in
/-- The trace identity at the second non-split place implies the reduction statement: under
the fundamental lemma, the matching cusp forms, the nonvanishing `κ`-lift and the elliptic test
functions, cyclic automorphic induction holds at two non-split supercuspidal places. -/
theorem cyclicRegularInductionAtNonsplitPlacesReduction_of_traceIdentity
    (h : CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW}) :
    CyclicRegularInductionAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW} := by
  intro hFL hCFM hGUNL hS1 F E _ _ _ _ _ _ _ _ σ l hl hcyc v₀ w₀ hw₀ v₁ w₁ hne hw₁ m T P hT hP
    hsc hconj
  obtain ⟨P₁, hP₁⟩ := (IsoClass.hasSupercuspidalComponent_iff T w₁.1).mp hsc
  obtain ⟨hirr, hτsc⟩ := (P₁.localComponent w₁.1).isSupercuspidal_iff_representation.mp hP₁
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r + 1 = (m + 1) * l :=
    ⟨(m + 1) * l - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.succ_ne_zero m) hl.ne_zero))⟩
  have hNFT := h hFL hCFM hGUNL F E σ l hl hcyc v₀ w₀ hw₀ v₁ w₁ hne hw₁ m T P hT hP hconj r hr P₁
    hirr hτsc.1
  let : Module.Finite F E := hcyc.1
  have : IsGalois F E := (IsCyclicAlgebra.isGalois_and_zpowers hcyc).1
  let : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
  let := FiniteCompletion.valuativeRel v₁
  let := FiniteCompletion.valuativeRel w₁.1
  have := FiniteCompletion.isNonarchimedeanLocalField v₁
  have := FiniteCompletion.isNonarchimedeanLocalField w₁.1
  have := LocalFieldTopology.generalLinear_t2Space (FiniteCompletion F v₁) ((m + 1) * l)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F v₁)
    ((m + 1) * l)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
    (FiniteCompletion F v₁) ((m + 1) * l)
  have := LocalFieldTopology.generalLinear_t2Space (FiniteCompletion E w₁.1) (m + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion E w₁.1)
    (m + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
    (FiniteCompletion E w₁.1) (m + 1)
  let : MeasurableSpace (GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁)) := borel _
  have : BorelSpace (GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁)) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (m + 1) (FiniteCompletion E w₁.1)) := borel _
  have : BorelSpace (GeneralLinear (m + 1) (FiniteCompletion E w₁.1)) := ⟨rfl⟩
  obtain ⟨κ, b, e₀, hκc, hκ, he₀, hσe₀, hmain⟩ := hNFT
  have hcyc₁ : IsCyclicAlgebra (uniquePlaceCompletionAutEquiv w₁ hw₁ σ) l := by
    have := isCyclicAlgebra_uniquePlace w₁ hw₁ σ (IsCyclicAlgebra.isGalois_and_zpowers hcyc).2
    rwa [hcyc.2.1] at this
  have : CharZero (FiniteCompletion F v₁) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v₁)).injective
  have : FiniteDimensional (FiniteCompletion F v₁) (FiniteCompletion E w₁.1) := hcyc₁.1
  have : IsModuleTopology (FiniteCompletion F v₁) (FiniteCompletion E w₁.1) :=
    isModuleTopology_adicCompletion w₁
  let μG : Measure (GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁)) := Measure.haar
  let μH : Measure (GeneralLinear (m + 1) (FiniteCompletion E w₁.1)) := Measure.haar
  obtain ⟨φ, f, a, hφ, hf, hmatch, ha, -, htr⟩ :=
    hS1 (FiniteCompletion F v₁) (FiniteCompletion E w₁.1)
      (uniquePlaceCompletionAutEquiv w₁ hw₁ σ) l (m + 1) hcyc₁ (Nat.succ_pos m) κ hκc hκ b e₀
      he₀ hσe₀ _ (P₁.localComponent w₁.1).representation hτsc hirr μG μH
  obtain ⟨a₀, k, Ξ, D, hD, A, c, ha₀, hind, hid⟩ := hmain μG μH
  have hadm : ∀ j : Fin l, IsAdmissible ((P₁.localComponent w₁.1).representation.comp
      (entrywiseAut (uniquePlaceCompletionAutEquiv w₁ hw₁ σ ^ (j : ℕ)) (m + 1)).toMonoidHom) :=
    fun j => isAdmissible_comp_continuousMulEquiv _ (entrywiseAutContinuous _ (m + 1)) hτsc.1
  have hsum := hid φ f (fun g hg => (hφ g hg).1) (fun x hx => (hf x hx).2.2.1) hmatch hadm
  rw [Finset.sum_congr rfl (fun (j : Fin l) _ => htr j j.2 (hadm j)), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin] at hsum
  have hk : k ≠ 0 := by
    rintro rfl
    rw [Finset.univ_eq_empty, Finset.sum_empty, eq_comm, nsmul_eq_mul] at hsum
    exact mul_ne_zero ha₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne_zero) ha) hsum
  exact ⟨r, (Ξ ⟨0, Nat.pos_of_ne_zero hk⟩).isoClass, (hind ⟨0, Nat.pos_of_ne_zero hk⟩).1⟩

end Langlands.TraceFormula
