import Langlands.TraceFormula.Ordinary.OutsideNormalizer

/-! Central weights, their sums inside the ambient matrices and twisted conjugation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Langlands.LocalFactor Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Matrix.Norms.Operator

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Adjoint

variable {W : Type*} [Group W] {R : TwistedMatrixLGroup W}
  {J : Type*} (A : J → AdjointTest R)

/-- Distinct central characters give independent spaces in the ambient matrix algebra. -/
theorem independent (ha : Function.Injective fun j => (A j).α) :
    iSupIndep fun j => (A j).space := by
  let f := fun j : J => fun z : twistFixed R => ((A j).α z : ℂ)
  have hi : Function.Injective f := by
    intro i j h
    exact ha (MonoidHom.ext fun z => Units.ext (congrFun h z))
  have he := iSupIndep.iInf (fun z : twistFixed R => (matrixAd z.val).eigenspace)
    (fun z => (matrixAd z.val).eigenspaces_iSupIndep)
  exact (he.comp hi).mono fun _ => inf_le_right

/-- The span of the selected weight spaces inside the matrices. -/
def weightSpan (S : Set J) : Submodule ℂ (Mat R.n) := ⨆ j ∈ S, (A j).space

theorem weightSpan_inter (ha : Function.Injective fun j => (A j).α) (S T : Set J) :
    weightSpan A (S ∩ T) = weightSpan A S ⊓ weightSpan A T := by
  have h : weightSpan A S = weightSpan A (S ∩ T) ⊔ weightSpan A (S \ T) := by
    have hs : S = S ∩ T ∪ S \ T := by ext; simp
    conv => lhs; rw [hs]
    exact iSup_union
  have hd : Disjoint (weightSpan A (S \ T)) (weightSpan A T) :=
    (independent A ha).disjoint_biSup_biSup Set.disjoint_sdiff_left
  have hl : weightSpan A (S ∩ T) ≤ weightSpan A T :=
    iSup₂_le fun j hj => le_iSup₂_of_le j hj.2 le_rfl
  rw [h, sup_inf_assoc_of_le _ hl, hd.eq_bot, sup_bot_eq]

theorem weightSpan_le_lie {G : Subgroup (ComplexGL R.n)} (S : Set J)
    (hG : ∀ j ∈ S, (A j).G ≤ G) : weightSpan A S ≤ matrixLie G := by
  refine iSup₂_le fun j hj X hX => ?_
  obtain ⟨c, hc, h0, hd⟩ := hX.1
  exact ⟨c, fun t => hG j hj (hc t), h0, hd⟩

variable [Fintype J]

def sumWeights : (∀ j, (A j).space) →ₗ[ℂ] weightSpan A Set.univ where
  toFun X := ⟨∑ j, (X j).val, Submodule.sum_mem _ fun j _ =>
    (show (A j).space ≤ weightSpan A Set.univ from le_iSup₂_of_le j (Set.mem_univ _) le_rfl)
      (X j).property⟩
  map_add' X Y := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' c X := Subtype.ext (by simp [Finset.smul_sum])

/-- Addition realizes the direct sum as a concrete subspace. -/
def sumEquiv (ha : Function.Injective fun j => (A j).α) :
    (∀ j, (A j).space) ≃ₗ[ℂ] weightSpan A Set.univ :=
  LinearEquiv.ofBijective (sumWeights A) (by
    constructor
    · intro X Y he
      have h := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp (independent A ha) Finset.univ
        (fun j => (X j).val) (fun j => (Y j).val)
        (fun j _ => ⟨(X j).property, (Y j).property⟩) (congrArg Subtype.val he)
      exact funext fun j => Subtype.ext (h j (Finset.mem_univ _))
    · intro Y
      have h : Y.val ∈ ⨆ j ∈ (Finset.univ : Finset J), (A j).space := by
        simpa [weightSpan] using Y.property
      obtain ⟨X, hx⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp h
      exact ⟨X, Subtype.ext hx⟩)

variable {g : ComplexGL R.n} {w : W} (hg : (g, w) ∈ R.group) (z : twistFixed R)

theorem sum_twist (X : ∀ j, (A j).space) :
    matrixAd (g * z.val) (sumWeights A X).val =
      ∑ j, ((A j).α z : ℂ) • (action (A j) g hg (X j)).val := by
  change matrixAd (g * z.val) (∑ j, (X j).val) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ad_mul, WeightEquiv.central_action z (X j), map_smul]
  rfl

omit [Fintype J] in
include hg in
theorem stable_span (S : Set J) :
    ∀ X ∈ weightSpan A S, matrixAd (g * z.val) X ∈ weightSpan A S := by
  suffices weightSpan A S ≤ (weightSpan A S).comap (matrixAd (g * z.val)) from
    fun _ hX => this hX
  refine iSup₂_le fun j hj X hX => ?_
  change matrixAd (g * z.val) X ∈ weightSpan A S
  have he : matrixAd z.val X = ((A j).α z : ℂ) • X :=
    WeightEquiv.central_action z (⟨X, hX⟩ : (A j).space)
  rw [ad_mul, he, map_smul]
  exact (show (A j).space ≤ weightSpan A S from le_iSup₂_of_le j hj le_rfl)
    ((A j).space.smul_mem _ (stable (A j) hg X hX))

/-- Conjugation by the twisted lift on the actual ambient subspace. -/
def spanAction (hg : (g, w) ∈ R.group) (z : twistFixed R) :
    Module.End ℂ (weightSpan A Set.univ) :=
  (matrixAd (g * z.val)).restrict (stable_span A hg z Set.univ)

theorem euler_spanAction (ha : Function.Injective fun j => (A j).α)
    (F : Module.End ℂ (∀ j, (A j).space))
    (hF : ∀ X j, F X j = ((A j).α z : ℂ) • action (A j) g hg (X j)) :
    eulerPolynomial F = eulerPolynomial (spanAction A hg z) := by
  rw [← eulerPolynomial_conj (sumEquiv A ha)]
  congr 1
  apply LinearMap.ext
  intro Y
  obtain ⟨X, rfl⟩ := (sumEquiv A ha).surjective Y
  change sumEquiv A ha (F ((sumEquiv A ha).symm (sumEquiv A ha X))) = _
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  change (∑ j, (F X j).val) = matrixAd (g * z.val) (sumWeights A X).val
  rw [sum_twist A hg z]
  exact Finset.sum_congr rfl fun j _ => by rw [hF]; rfl

end Langlands.TraceFormula.Ordinary.OutsideRatios.Adjoint
