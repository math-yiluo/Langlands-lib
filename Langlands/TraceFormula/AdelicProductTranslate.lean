import Langlands.TraceFormula.DivisionAlgebraProductTraceComparisonStatement

/-! # Left translation of factored adelic tests -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

namespace Langlands.TraceFormula

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "V" => Langlands.Global.FinitePlace F
local notation "A" => AdelicGroupPoints F G
local notation "P" => fun p : V => PlaceGroupPoints F G (Sum.inr p)
local notation "pval" => fun p : V => atPlace F G (Sum.inr p)

/-- A translated product is still factored after including the places where the translating
point does not belong to the specified integral subgroup. -/
theorem IsAdelicInfiniteFactorization.leftTranslate
    {S S' : Finset V} (hS : S ⊆ S') {φInf : InfiniteAdelicGroupPoints F G → ℂ}
    {φ : (p : V) → P p → ℂ} {U : (p : V) → Subgroup (P p)} {f : A → ℂ}
    (hf : IsAdelicInfiniteFactorization F G S φInf φ U f)
    (a : A) (ha : ∀ p ∉ S', pval p a ∈ U p)
    {φ' : (p : V) → P p → ℂ}
    (hφ : ∀ p ∈ S', ∀ x : P p,
      φ' p x = if p ∈ S then φ p ((pval p a)⁻¹ * x)
        else (U p : Set (P p)).indicator (fun _ => 1) ((pval p a)⁻¹ * x)) :
    IsAdelicInfiniteFactorization F G S'
      (fun x => φInf ((infinite F G a)⁻¹ * x)) φ' U (fun x => f (a⁻¹ * x)) := by
  intro x
  have hmul (p : V) : pval p (a⁻¹ * x) = (pval p a)⁻¹ * pval p x := by
    rw [map_mul, map_inv]
  have hInf : infinite F G (a⁻¹ * x) = (infinite F G a)⁻¹ * infinite F G x := by
    rw [map_mul, map_inv]
  have hmem (p : V) (hp : p ∉ S') : pval p (a⁻¹ * x) ∈ U p ↔ pval p x ∈ U p := by
    rw [hmul]
    constructor
    · intro hx
      simpa only [mul_inv_cancel_left] using (U p).mul_mem (ha p hp) hx
    · exact (U p).mul_mem ((U p).inv_mem (ha p hp))
  change f (a⁻¹ * x) = _
  rw [hf (a⁻¹ * x)]
  by_cases hnew : ∀ p ∉ S', pval p x ∈ U p
  · have hnew' : x ∈ {y : A | ∀ p ∉ S', pval p y ∈ U p} := hnew
    rw [Set.indicator_of_mem hnew']
    by_cases hold : ∀ p ∉ S, pval p (a⁻¹ * x) ∈ U p
    · have hold' : a⁻¹ * x ∈ {y : A | ∀ p ∉ S, pval p y ∈ U p} := hold
      rw [Set.indicator_of_mem hold', hInf]
      congr 1
      calc
        (∏ p ∈ S, φ p (pval p (a⁻¹ * x))) = ∏ p ∈ S, φ' p (pval p x) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [hφ p (hS hp), ite_eq_left hp, hmul]
        _ = ∏ p ∈ S', φ' p (pval p x) := by
          apply Finset.prod_subset hS
          intro p hp hnp
          rw [hφ p hp, ite_eq_right hnp, ← hmul, Set.indicator_of_mem (hold p hnp)]
    · have hold' : a⁻¹ * x ∉ {y : A | ∀ p ∉ S, pval p y ∈ U p} := hold
      rw [Set.indicator_of_notMem hold']
      push Not at hold
      obtain ⟨p, hp, hbad⟩ := hold
      have hp' : p ∈ S' := by
        by_contra hnp
        exact hbad ((hmem p hnp).mpr (hnew p hnp))
      have hz : φ' p (pval p x) = 0 := by
        rw [hφ p hp', ite_eq_right hp, ← hmul, Set.indicator_of_notMem hbad]
      rw [Finset.prod_eq_zero hp' hz, mul_zero]
  · have hold : ¬ ∀ p ∉ S, pval p (a⁻¹ * x) ∈ U p := fun h =>
      hnew fun p hp => (hmem p hp).mp (h p (fun hsp => hp (hS hsp)))
    have hnew' : x ∉ {y : A | ∀ p ∉ S', pval p y ∈ U p} := hnew
    have hold' : a⁻¹ * x ∉ {y : A | ∀ p ∉ S, pval p y ∈ U p} := hold
    rw [Set.indicator_of_notMem hold', Set.indicator_of_notMem hnew']

end Langlands.TraceFormula

namespace Langlands.Global.ArchimedeanGL

open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Left translation of the smooth compactly supported kernel on the full archimedean group. -/
def SmoothCompactKernel.leftTranslate (f : SmoothCompactKernel K n) (a : InfiniteAdelicGL K n) :
    SmoothCompactKernel K n := by
  let e := archimedeanGLCoordinates K n
  refine ⟨⟨fun x => f.val.val (a⁻¹ * x), ?_⟩,
    f.property.comp_homeomorph (Homeomorph.mulLeft a⁻¹)⟩
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ℂ) ∞
    (fun x : ArchimedeanGL K n => f.val.val (a⁻¹ * e.symm x))
  have ha : ContMDiff 𝓘(ℝ, ArchimedeanMatrix K n) 𝓘(ℝ, ArchimedeanMatrix K n) ∞
      (fun x : ArchimedeanGL K n => e a⁻¹ * x) := contMDiff_const.mul contMDiff_id
  simpa only [Function.comp_def, map_mul, e, ContinuousMulEquiv.symm_apply_apply] using
    f.val.property.comp ha

@[simp] theorem SmoothCompactKernel.leftTranslate_apply (f : SmoothCompactKernel K n)
    (a x : InfiniteAdelicGL K n) : (f.leftTranslate a).val.val x = f.val.val (a⁻¹ * x) := rfl

end Langlands.Global.ArchimedeanGL
