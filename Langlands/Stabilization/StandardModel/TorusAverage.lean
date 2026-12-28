import Langlands.Stabilization.StandardModel.QuotientReductive
import Mathlib.Algebra.Field.GeomSum

/-! Averaging matrix polynomials along a torus by a finite sum of translations. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusAverage

open Endoscopy.Parameter Coefficient MvPolynomial LaurentImage WeylCoordinates

variable {n d : ℕ} {T : Subgroup (ComplexGL n)}

theorem finite_span {X Y : Type} (f : X → Y → ℂ) {I : Type} [Fintype I]
    (a : I → X → ℂ) (b : I → Y → ℂ) (h : ∀ x y, f x y = ∑ i, a i x * b i y) :
    (Submodule.span ℂ (Set.range f)).FG := by
  apply (Submodule.fg_span (R := ℂ) (Set.finite_range b)).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  have e : f x = ∑ i, a i x • b i := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i,rfl⟩)

theorem support {X : Type} (f : X → Points d → ℂ)
    (h : (Submodule.span ℂ (Set.range f)).FG) (hf : ∀ x, f x ∈ functions d) :
    ∃ s : Finset (Lattice d), ∀ x,
      f x ∈ Submodule.span ℂ (torusCharacter '' (s : Set _)) := by
  obtain ⟨t,ht⟩ := h
  have he : (t : Set (Points d → ℂ)) ⊆
      (Submodule.span ℂ (Set.range (torusCharacter (d := d))) : Set (Points d → ℂ)) := by
    apply Submodule.span_le.mp
    rw [ht]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact hf x
  obtain ⟨u,hu,hsub⟩ := Submodule.subset_span_finite_of_subset_span he
  choose a ha using fun i : u => hu i.property
  refine ⟨Finset.univ.image a,fun x => ?_⟩
  have hx : f x ∈ Submodule.span ℂ (t : Set _) := by
    rw [ht]
    exact Submodule.subset_span ⟨_,rfl⟩
  refine Submodule.span_mono ?_ (Submodule.span_le.mpr hsub hx)
  intro y hy
  exact ⟨a ⟨y,hy⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),ha ⟨y,hy⟩⟩

theorem average (s : Finset (Lattice d)) :
    ∃ (w : Points d) (k : ℕ), 0 < k ∧
      ∀ f ∈ Submodule.span ℂ (torusCharacter '' (s : Set _)), ∀ z : Points d,
        ∑ i ∈ Finset.range k, f (z*w^i) = ∑ i ∈ Finset.range k, f (w^i) := by
  obtain ⟨w,hw,hi⟩ := TorsionSeparation.exists_point (insert 0 s)
  obtain ⟨k,hk,hpow⟩ := hw.exists_pow_eq_one
  refine ⟨w,k,hk,fun f hf z => ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,ha,rfl⟩ := hf
    by_cases h : a = 0
    · simp [h,torusCharacter]
    let χ : Points d →* ℂ :=
      { toFun := torusCharacter a
        map_one' := by simp [torusCharacter]
        map_mul' := by intros; simp [torusCharacter,mul_zpow,Finset.prod_mul_distrib] }
    have hn : χ w ≠ 1 := by
      intro he
      apply h
      apply hi (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _)
      exact he.trans (by simp [torusCharacter])
    change ∑ i ∈ Finset.range k, χ (z*w^i) = ∑ i ∈ Finset.range k, χ (w^i)
    have he : χ w ^ k = 1 := by rw [← map_pow,hpow,map_one]
    simp only [map_mul,map_pow,← Finset.mul_sum,geom_sum_eq hn,he,
      sub_self,zero_div,mul_zero]
  | zero => simp
  | add _ _ _ _ hu hv => simp only [Pi.add_apply,Finset.sum_add_distrib,hu,hv]
  | smul _ _ _ hu => simp only [Pi.smul_apply,← Finset.smul_sum,hu]

theorem invariant (c : TorusChart T) (p : Equations n) :
    ∃ (q : Equations n) (k : ℕ), 0 < k ∧
      (∀ t ∈ T, ∀ x, eval (matrixCoords (t*x)) q = eval (matrixCoords x) q) ∧
      ∀ x b, (∀ t ∈ T, eval (matrixCoords (t*x)) p = b) → eval (matrixCoords x) q = k*b := by
  let F (x : ComplexGL n) (z : Points c.rank) := eval (matrixCoords ((c.coord z).val*x)) p
  have hf : (Submodule.span ℂ (Set.range F)).FG := by
    obtain ⟨I,hI,a,b,h⟩ := PolynomialDensity.separated (⊤ : Subgroup (ComplexGL n)) p
    refine finite_span F (fun i x => b i ⟨x,trivial⟩)
      (fun i z => a i ⟨(c.coord z).val,trivial⟩) ?_
    intro x z
    exact (h ⟨_,trivial⟩ ⟨_,trivial⟩).trans
      (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hr (x) : F x ∈ functions c.rank := by
    obtain ⟨q,hq⟩ := matrixCoords_translate 1 x p
    have h (z) : eval (matrixCoords (c.coord z).val) q = F x z := by
      rw [hq,one_mul]
    rw [← funext h]
    exact eval_mem q _ (entries c)
  obtain ⟨s,hs⟩ := support F hf hr
  obtain ⟨w,k,hk,hw⟩ := average s
  choose q hq using fun i : ℕ => matrixCoords_translate (c.coord (w^i)).val 1 p
  let Q := ∑ i ∈ Finset.range k, q i
  have he (x) : eval (matrixCoords x) Q = ∑ i ∈ Finset.range k, F x (w^i) := by
    simp only [Q,map_sum,hq,mul_one,F]
  refine ⟨Q,k,hk,?_,?_⟩
  · intro t ht x
    obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,ht⟩
    rw [he,he,← hw _ (hs x) z]
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [mul_comm z,map_mul,Subgroup.coe_mul,hz,mul_assoc]
  · intro x b hb
    rw [he]
    simp only [F,fun z => hb _ (c.coord z).property,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]

end Langlands.Stabilization.StandardModel.TorusAverage
