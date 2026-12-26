import Langlands.Stabilization.StandardModel.FinitePlaceProduct
import Langlands.Global.AdelicL2CommonLevel

/-! # Finite row reduction for symmetric adelic tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.StandardModel
open Global Global.HeckeData

namespace FinitePlaceProduct

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : Symmetries F G} {v : Place F}

local notation "V" => PlaceGroupPoints F G v
local notation "H" => (D.symmetric σ)

private def slice (f : H) (x : V) (y : (awayKernel F G {v})) : ℂ := f.val (ofPlace F G v x * y.val)

private def col (f : H) (y : (awayKernel F G {v})) : D.localTests σ v :=
  ⟨fun x => slice f x y, Submodule.subset_span ⟨f, y, rfl⟩⟩

private def row (f : H) (x : V) : D.awayTests σ v :=
  ⟨slice f x, Submodule.subset_span ⟨f, x, rfl⟩⟩

private theorem recover (f : H) (a : AdelicGroupPoints F G) :
    slice f (atPlace F G v a) (awayPart v a) = f.val a := by
  simp [slice, awayPart]

private theorem prod_slice (h : D.Splits σ v) (f : D.localTests σ v) (g : D.awayTests σ v)
    (x : V) (y : (awayKernel F G {v})) : slice (D.prodAt σ v h f g) x y = f.val x * g.val y := by
  have h₁ : atPlace F G v (ofPlace F G v x * y.val) = x := by
    rw [map_mul, atPlace_ofPlace_same, y.property v (Finset.mem_singleton_self _), mul_one]
  have h₂ : awayPart v (ofPlace F G v x * y.val) = y := by
    apply Subtype.ext
    simp [awayPart, h₁]
  change f.val (atPlace F G v _) * g.val (awayPart v _) = _
  rw [h₁, h₂]

/-- The same central translation works on every column, by multiplying
it by one fixed row nonzero at the given complementary point. -/
private theorem shift (h : D.Splits σ v) (f : H) (x : V) (y : (awayKernel F G {v}))
    (hn : slice f x y ≠ 0) (b : AdelicGroupPoints F G) (z : D.X)
    (he : b * z.val = ofPlace F G v x * y.val) :
    ∃ c : ℂ, ∀ w : (awayKernel F G {v}), slice f x w = c * slice f (atPlace F G v b) w := by
  refine ⟨slice f x (awayPart v b) * ((D.χ z)⁻¹ : ℂˣ).val / slice f x y, fun w => ?_⟩
  let g := D.prodAt σ v h (col f w) (row f x)
  have eq := g.property.1.2.2.1 b z
  rw [he, ← recover (v := v) g b] at eq
  change slice g x y = _ at eq
  rw [show g = D.prodAt σ v h (col f w) (row f x) from rfl, prod_slice, prod_slice] at eq
  change slice f x w * slice f x y =
    slice f (atPlace F G v b) w * slice f x (awayPart v b) * ((D.χ z)⁻¹ : ℂˣ).val at eq
  apply mul_right_cancel₀ hn
  rw [eq]
  field_simp

private def Covered (f : H) (T : Finset V) : Prop :=
  ∀ x : V, (∃ y : (awayKernel F G {v}), slice f x y ≠ 0) → ∃ t ∈ T, ∃ c : ℂ,
    ∀ w : (awayKernel F G {v}), slice f x w = c * slice f t w

private theorem finite_rows (p : FinitePlace F) (h : D.Splits σ (.inr p)) (f : H) :
    ∃ T : Finset (PlaceGroupPoints F G (.inr p)), Covered f T := by
  let v : Place F := .inr p
  obtain ⟨C, hC, hs⟩ := f.property.1.2.1
  obtain ⟨B, -, -, hl, -⟩ := f.property.1.2.2.2
  let q := atPlace F G v
  let j := fun x => finite F G (ofPlace F G v x)
  have hj : Continuous j := (finite F G).continuous.comp (continuous_ofPlace F G v)
  let U := fun t : PlaceGroupPoints F G v => {x | j (x * t⁻¹) ∈ B.level}
  have ho : ∀ t, IsOpen (U t) := fun t => B.level.isOpen.preimage
    (hj.comp (continuous_id.mul continuous_const))
  have hc : q '' C ⊆ ⋃ t, U t := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, show j (x * x⁻¹) ∈ B.level by simp [j]⟩
  obtain ⟨T, ht⟩ := (hC.image q.continuous).elim_finite_subcover U ho hc
  refine ⟨T, ?_⟩
  rintro x ⟨y, hy⟩
  obtain ⟨b, hb, z, e⟩ := hs _ hy
  obtain ⟨c, ec⟩ := shift h f x y hy b z e
  obtain ⟨t, ht, hu⟩ := Set.mem_iUnion₂.mp (ht ⟨b, hb, rfl⟩)
  refine ⟨t, ht, c, fun w => ?_⟩
  have ep : ofFinite F G (j (q b * t⁻¹)) = ofPlace F G v (q b * t⁻¹) :=
    ofFinite_finite_of_atPlace_inl fun u => atPlace_ofPlace_of_ne F G v (.inl u) (by simp [v]) _
  have eq := hl (j (q b * t⁻¹)) hu (ofPlace F G v t * w.val)
  rw [ep, map_mul, map_inv, mul_assoc, inv_mul_cancel_left] at eq
  exact (ec w).trans (congrArg (c * ·) eq)

private def pure (h : D.Splits σ v) := Set.range
  (fun x : D.localTests σ v × D.awayTests σ v => D.prodAt σ v h x.1 x.2)

private theorem span_of_covered (h : D.Splits σ v) (T : Finset V) (f : H) (hf : Covered f T) :
    f ∈ Submodule.span ℂ (pure h) := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    have hz : f = 0 := by
      apply Subtype.ext
      funext a
      change f.val a = 0
      rw [← recover (v := v) f a]
      by_contra hn
      obtain ⟨t, ht, _⟩ := hf _ ⟨_, hn⟩
      exact Finset.notMem_empty t ht
    rw [hz]
    exact Submodule.zero_mem _
  | @insert t T _ ih =>
    by_cases hn : ∃ y, slice f t y ≠ 0
    · obtain ⟨y, hy⟩ := hn
      let k := (slice f t y)⁻¹
      let u := D.prodAt σ v h (col f y) (row f t)
      let g := f - k • u
      have eg (x : V) (w : (awayKernel F G {v})) : slice g x w =
          slice f x w - k * (slice f x y * slice f t w) := by
        change slice f x w - k * slice u x w = _
        rw [show u = D.prodAt σ v h (col f y) (row f t) from rfl, prod_slice]
        rfl
      have hc : Covered g T := by
        rintro x ⟨w, hw⟩
        have hx : ∃ b, slice f x b ≠ 0 := by
          by_contra! hx
          simp [eg, hx] at hw
        obtain ⟨s, hs, c, e⟩ := hf x hx
        have ec (b : (awayKernel F G {v})) : slice g x b = c * slice g s b := by
          rw [eg, eg, e b, e y]
          ring
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exfalso
          apply hw
          rw [ec, eg, show k = (slice f s y)⁻¹ from rfl, ← mul_assoc,
            inv_mul_cancel₀ hy, one_mul, sub_self, mul_zero]
        · exact ⟨s, hs, c, ec⟩
      have hu : u ∈ Submodule.span ℂ (pure h) :=
        Submodule.subset_span ⟨(col f y, row f t), rfl⟩
      have hm := Submodule.add_mem _ (ih g hc) (Submodule.smul_mem _ k hu)
      simpa [g] using hm
    · apply ih
      rintro x ⟨y, hy⟩
      obtain ⟨s, hs, c, e⟩ := hf x ⟨y, hy⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact (hn ⟨y, fun e₀ => hy (by rw [e y, e₀, mul_zero])⟩).elim
      · exact ⟨s, hs, c, e⟩

private def evaluate (l : D.localTests σ v →ₗ[ℂ] ℂ) : D.symmetric σ →ₗ[ℂ] ((awayKernel F G {v}) → ℂ) where
  toFun f y := l (col f y)
  map_add' f g := by
    funext y
    exact map_add l (col f y) (col g y)
  map_smul' c f := by
    funext y
    exact map_smul l c (col f y)

private theorem eval_prod (h : D.Splits σ v) (l : D.localTests σ v →ₗ[ℂ] ℂ)
    (f : D.localTests σ v) (g : D.awayTests σ v) :
    evaluate l (D.prodAt σ v h f g) = (l f) • g.val := by
  funext y
  have e : col (D.prodAt σ v h f g) y = g.val y • f := by
    apply Subtype.ext
    funext x
    exact (prod_slice h f g x y).trans (mul_comm _ _)
  change l (col _ y) = l f * g.val y
  rw [e, map_smul, smul_eq_mul, mul_comm]

private theorem unique_product (h : D.Splits σ v) (ht : Submodule.span ℂ (pure h) = ⊤)
    (l : D.localTests σ v →ₗ[ℂ] ℂ) (r : D.awayTests σ v →ₗ[ℂ] ℂ) :
    ∃! A : D.symmetric σ →ₗ[ℂ] ℂ, ∀ f g, A (D.prodAt σ v h f g) = l f * r g := by
  have he : Submodule.span ℂ (pure h) ≤ (D.awayTests σ v).comap (evaluate l) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, g⟩, rfl⟩
    change evaluate l (D.prodAt σ v h f g) ∈ D.awayTests σ v
    rw [eval_prod]
    exact Submodule.smul_mem _ _ g.property
  rw [ht] at he
  let A := (evaluate l).codRestrict (D.awayTests σ v) fun x => he (Submodule.mem_top (x := x))
  have e (f : D.localTests σ v) (g : D.awayTests σ v) :
      (r.comp A) (D.prodAt σ v h f g) = l f * r g := by
    have eq : A (D.prodAt σ v h f g) = l f • g := Subtype.ext (eval_prod h l f g)
    rw [LinearMap.comp_apply, eq, map_smul, smul_eq_mul]
  refine ⟨r.comp A, e, fun B hB => LinearMap.ext_on ht ?_⟩
  rintro _ ⟨⟨f, g⟩, rfl⟩
  exact (hB f g).trans (e f g).symm

end FinitePlaceProduct

open FinitePlaceProduct

theorem finitePlaceProduct : FinitePlaceProductStatement := by
  intro F _ _ G _ D σ p h
  have ht : Submodule.span ℂ (pure h) = ⊤ := by
    apply top_unique
    intro f _
    obtain ⟨T, hf⟩ := finite_rows p h f
    exact span_of_covered h T f hf
  exact ⟨ht, unique_product h ht⟩

end Langlands.Stabilization.StandardModel
