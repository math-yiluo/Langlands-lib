import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.CuspFormRingEquiv
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.TraceFormula.CyclicFinitePlaceSelection
import Langlands.TraceFormula.WeilFinitePlaceProjection

/-! # Split finite-place tests on the upper completions -/

noncomputable section

namespace Langlands.TraceFormula

open BaseChange Global Global.AdelicFunctoriality Global.AdelicGroupPoints
open scoped FiniteExtension BigOperators

universe u v w

private theorem exists_splitFactorIndex {F : Type u} [Field F] {B : Type v}
    [Field B] [Algebra F B] {I : Type w} [Fintype I] (f : (I → F) →ₐ[F] B) :
    ∃ i : I, ∀ x, f x = algebraMap F B (x i) := by
  classical
  let a (i : I) : I → F := Pi.single i 1
  have hsum : (∑ i, a i) = 1 := by
    funext i
    simp [a, Finset.sum_apply, Pi.single_apply]
  obtain ⟨i, hi⟩ : ∃ i, f (a i) ≠ 0 := by
    by_contra! h
    have he := congrArg f hsum
    rw [map_sum, Finset.sum_eq_zero (fun j _ => h j), map_one] at he
    exact zero_ne_one he
  have hmul (x : I → F) : a i * x = a i * algebraMap F (I → F) (x i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [a, Pi.algebraMap_apply]
    · simp [a, Pi.single_eq_of_ne h]
  have hid : a i * a i = a i := by
    simpa [a, Pi.single_eq_same, map_one, mul_one] using hmul (a i)
  have hfi : f (a i) = 1 := mul_left_cancel₀ hi (by rw [← map_mul, hid, mul_one])
  refine ⟨i, fun x => ?_⟩
  simpa only [map_mul, hfi, one_mul, AlgHom.commutes] using congrArg f (hmul x)

private theorem exists_splitFactorEquiv {F : Type u} [Field F] {I : Type v} [Fintype I]
    {J : Type w} {B : J → Type u} [∀ j, Field (B j)] [∀ j, Algebra F (B j)]
    (e : (I → F) ≃ₐ[F] (∀ j, B j)) :
    ∃ a : J ≃ I, ∀ x j, e x j = algebraMap F (B j) (x (a j)) := by
  classical
  choose a ha using fun j : J =>
    exists_splitFactorIndex ((Pi.evalAlgHom F B j).comp e.toAlgHom)
  change ∀ (j : J) (x : I → F), e x j = algebraMap F (B j) (x (a j)) at ha
  have hinj : Function.Injective a := by
    intro j k hjk
    by_contra h
    obtain ⟨x, hx⟩ := e.surjective (Pi.single j (1 : B j))
    have hj : x (a j) = 1 := (algebraMap F (B j)).injective (by
      rw [← ha j, hx, Pi.single_eq_same, map_one])
    have hk : x (a k) = 0 := (algebraMap F (B k)).injective (by
      rw [← ha k, hx, Pi.single_eq_of_ne (Ne.symm h), map_zero])
    exact one_ne_zero (hj.symm.trans ((congrArg x hjk).trans hk))
  have hsurj : Function.Surjective a := by
    intro i
    by_contra! h
    have hz : e (Pi.single i 1) = 0 := by
      funext j
      rw [ha j, Pi.single_eq_of_ne (h j), map_zero]
      rfl
    have hzero := congrFun (e.injective (hz.trans (map_zero e).symm)) i
    exact one_ne_zero (by simpa only [Pi.single_eq_same, Pi.zero_apply] using hzero)
  exact ⟨Equiv.ofBijective a ⟨hinj, hsurj⟩, fun x j => ha j x⟩

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ) (p : FinitePlace K) (m : ℕ)

local notation "Kᵥ" => p.adicCompletion K
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr p)
local notation "Gᵥ" => GeneralLinear n Kᵥ
local notation "Places" => FinitePlacesAbove L p
local notation "Upper[" w "]" => FiniteLocalGL L n (Subtype.val w)

private local instance : Algebra Kᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr p)

set_option maxHeartbeats 900000 in
/-- The canonical upper matrix components of a split tensor are the ordered
matrix components transported to the corresponding upper completions. -/
theorem exists_splitUpperMatrixCoordinates
    (σ : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ))
    (hc : ∀ z, c (localGalois K L σ (.inr p) z) = splitCyclicShift Kᵥ (m + 1) (c z)) :
    ∃ (a : Places ≃ Fin (m + 1)) (b : ∀ w : Places, Gᵥ ≃ₜ* Upper[w]),
      (∀ (g : GeneralLinear n Eᵥ) (w : Places),
        finiteTensorMatrixComponent K L p w n g =
          b w (splitFinitePlaceGLCoordinates K L n p m c g (a w))) ∧
      ∀ (w : Places) (f : Gᵥ → ℂ), HasVanishingConstantTerms f →
        HasVanishingConstantTerms (f ∘ (b w).symm) := by
  let e : Eᵥ ≃ₐ[Kᵥ] (∀ w : Places, w.val.adicCompletion L) :=
    AlgEquiv.ofBijective (finiteTensorMap p) ((completedTensorComparison K L).1 p)
  obtain ⟨a, ha⟩ := exists_splitFactorEquiv (c.symm.trans e)
  have hd (w : Places) : Module.finrank Kᵥ (w.val.adicCompletion L) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      (completionMap_bijective_of_cyclicShiftSplit p σ (m + 1) ⟨c, hc⟩ w)
  let b (w : Places) : Gᵥ ≃ₜ* Upper[w] :=
    generalLinearRingEquiv (degreeOneCompletionEquiv p w (hd w)).toRingEquiv
      (degreeOneCompletionEquiv_bicontinuous p w (hd w)).1
      (degreeOneCompletionEquiv_bicontinuous p w (hd w)).2
  refine ⟨a, b, ?_, ?_⟩
  · intro g w
    apply Units.ext
    apply Matrix.ext
    intro i j
    have h := ha (c (g i j)) w
    change e (c.symm (c (g i j))) w = algebraMap Kᵥ _ (c (g i j) (a w)) at h
    rw [c.symm_apply_apply] at h
    exact h
  · intro w f hf
    exact hasVanishingConstantTerms_comp_ringEquiv (degreeOneCompletionEquiv p w (hd w)).symm.toRingEquiv
      (degreeOneCompletionEquiv_bicontinuous p w (hd w)).2
      (degreeOneCompletionEquiv_bicontinuous p w (hd w)).1 hf

open HarmonicAnalysis in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 900000 in
/-- Pulling back each ordered factor to its upper completion recovers the
split tensor test on the localized Weil point. -/
theorem exists_splitUpperPlaceTests
    (h : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (σ : L ≃ₐ[K] L) (c : Eᵥ ≃ₐ[Kᵥ] (Fin (m + 1) → Kᵥ))
    (hc : ∀ z, c (localGalois K L σ (.inr p) z) = splitCyclicShift Kᵥ (m + 1) (c z))
    (φ : Fin (m + 1) → SchwartzBruhat Gᵥ) :
    letI : Fintype Places := Fintype.ofFinite _
    ∃ (a : Places ≃ Fin (m + 1)) (ψ : ∀ w : Places, SchwartzBruhat Upper[w]),
      (∀ (g : AdelicGroupPoints K (cyclicWeilGroup K L n)),
        (∏ w, ψ w (GlobalizationTensor.finiteComponent L n w.val
          (cyclicWeilAdelicMap K L n g))) =
        ∏ i, φ i (splitFinitePlaceGLCoordinates K L n p m c
          (localPointsEquiv K L n (.inr p) (atPlace K (cyclicWeilGroup K L n) (.inr p) g)) i)) ∧
      (∀ w, HasVanishingConstantTerms (⇑(φ (a w))) → HasVanishingConstantTerms (⇑(ψ w))) ∧
      ∀ w x, ∃ y, ψ w x = φ (a w) y := by
  let : Fintype Places := Fintype.ofFinite _
  obtain ⟨a, b, hb, hcusp⟩ := exists_splitUpperMatrixCoordinates K L n p m σ c hc
  refine ⟨a, fun w => Hecke.TestFunction.pullback (b w).symm.toHomeomorph (φ (a w)),
    fun g => ?_, fun w => hcusp w (φ (a w)), fun w x => ⟨(b w).symm x, rfl⟩⟩
  let x : GeneralLinear n Eᵥ :=
    localPointsEquiv K L n (.inr p) (atPlace K (cyclicWeilGroup K L n) (.inr p) g)
  rw [← a.prod_comp]
  apply Finset.prod_congr rfl
  intro w _
  rw [Hecke.TestFunction.pullback_apply, finiteComponent_cyclicWeilAdelicMap K L p w n h,
    hb x w]
  exact congrArg (φ (a w)) ((b w).symm_apply_apply _)

end Langlands.TraceFormula
