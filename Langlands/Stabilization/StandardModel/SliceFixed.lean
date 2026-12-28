import Langlands.Stabilization.StandardModel.SliceSum

/-! Fixed points of a regular affine action on a torus translate. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SliceNormalizer

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair TorsionCoset
  WeylRestriction
open WeylTorusSum (fixed)
open WeylDisplacement (point covers Move)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s t : ComplexGL n}
  {R X : Finset (ComplexGL n)}

theorem finite_centralizer (D : WeylFibre A A) (hn : A ≤ Subgroup.normalizer (D.base.T : Set _))
    (w : D.W) (hd : (D.action w - 1).det ≠ 0) : Finite (full A (D.rep w)) := by
  let _ := D.finite
  choose f hf using fun z : full A (D.rep w) => (D.complete z.val z.property.1 (hn z.property.1)).exists
  by_contra h
  let _ : Infinite (full A (D.rep w)) := ⟨h⟩
  apply (InfiniteCenter.ratios f Subtype.val Subtype.val_injective ?_).not_finite
    (InfiniteCenter.fixed_finite D w hd)
  intro x y he
  have hx := hf x
  rw [he] at hx
  exact ⟨by simpa [mul_assoc] using D.base.T.mul_mem (D.base.T.inv_mem hx) (hf y),
    Subgroup.mul_mem _ (Subgroup.inv_mem _ x.property.2) y.property.2⟩

variable (P : BasedTorus (cent G s)) (D : WeylFibre (group G s P.T) (group G s P.T))
  (hD : D.base.T = P.T) (w : D.W) (hd : (D.action w - 1).det ≠ 0)

include hD hd in
theorem relevant (ha : Algebraic G) (ht : t ∈ coset s P.T)
    (hw : D.rep w ∈ full (group G s P.T) t) : Relevant G t := by
  let Z := EllipticLift.Z (full G t)
  let _ := FiniteComponents.finite ha
  let u (z : Z) : G := ⟨z.val,z.property.1.1⟩
  have hn : group G s P.T ≤ Subgroup.normalizer (D.base.T : Set _) := by
    rw [hD]; exact fun _ hx => hx.2.1
  change Finite Z
  by_contra h
  let _ : Infinite Z := ⟨h⟩
  apply (InfiniteCenter.ratios (fun z : Z => OrbitCount.projection G (u z)) Subtype.val
    Subtype.val_injective ?_).not_finite (finite_centralizer D hn w hd)
  intro x y he
  have hz := Z.mul_mem (Z.inv_mem x.property) y.property
  have hxy : (x.val)⁻¹*y.val ∈ neutral G := by
    change ((u x)⁻¹ * u y).val ∈ neutral G
    rw [← OrbitCount.mem,map_mul,map_inv,inv_mul_eq_one]
    exact he
  have hc : (x.val)⁻¹*y.val ∈ Subgroup.centralizer (P.T : Set _) :=
    Subgroup.mem_centralizer_iff.mpr fun _ hx => Subgroup.mem_centralizer_iff.mp hz.2 _
      (CommutingPair.le G t (neutral_le_self _ (inside P ht hx)))
  have hm : D.rep w ∈ full G t := ⟨neutral_le_self _ hw.1.1,hw.2⟩
  refine ⟨of_normalizes hxy (Subgroup.centralizer_le_normalizer _ hc) ht ?_,
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hz.2 _ hm).symm⟩
  rw [Subgroup.mem_centralizer_singleton_iff.mp hz.1.2,mul_inv_cancel_right]
  exact ht

include hD hd in
theorem exists_fixed : ∃ t ∈ coset s P.T, D.rep w ∈ full (group G s P.T) t := by
  obtain ⟨a,ha,he⟩ := mem (show D.rep w ∈ group G s P.T from (D.mem w).1) (self P.T s)
  rw [← hD] at ha
  obtain ⟨v,rfl⟩ := covers D.base ha
  obtain ⟨z,hz⟩ := WeylDisplacement.full D w hd v
  have hm : point D.base (v*z) ∈ P.T := hD.le (D.base.chart.coord (v*z)).property
  refine ⟨_,⟨_,hm,rfl⟩,(D.mem w).1,Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
  unfold Move at hz
  calc
    _ = (s * point D.base v) * (D.rep w * point D.base (v*z)) := by rw [he]; group
    _ = _ := by rw [hz,map_mul]; group

include hD in
theorem offset (ht : t ∈ coset s P.T) (hw : D.rep w ∈ full (group G s P.T) t) (x : ComplexGL n) :
    x ∈ coset s P.T ∧ D.rep w ∈ full (group G s P.T) x ↔ t⁻¹ * x ∈ fixed D w := by
  have hc := Subgroup.mem_centralizer_singleton_iff.mp hw.2
  rw [← same ht,fixed,hD,Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff]
  have he : x ∈ coset t P.T ↔ t⁻¹*x ∈ P.T := by
    constructor
    · rintro ⟨a,ha,rfl⟩; simpa
    · exact fun h => ⟨_,h,mul_inv_cancel_left _ _⟩
  rw [he,full,Subgroup.mem_inf,and_iff_right (show D.rep w ∈ group G s P.T from hw.1),
    Subgroup.mem_centralizer_singleton_iff]
  apply and_congr_right
  intro _
  have hi : D.rep w * t⁻¹ = t⁻¹ * D.rep w := (show Commute (D.rep w) t from hc).inv_right
  rw [← mul_assoc (D.rep w),hi,mul_assoc,mul_assoc,mul_right_inj,eq_comm]

def atFixed (G : Subgroup (ComplexGL n)) (D : WeylFibre A A) (w : D.W)
    (hd : (D.action w - 1).det ≠ 0) (t : ComplexGL n) : ℝ :=
  let _ : Finite (fixed D w) := InfiniteCenter.fixed_finite D w hd
  let _ := Fintype.ofFinite (fixed D w)
  (∑ y : fixed D w, (rootSign (roots G D (t*y.val)) (D.action w) : ℝ)) *
    ((D.action w - 1).det.natAbs : ℝ)⁻¹

include hD hd in
theorem column (ha : Algebraic G) (hX : Slice P X) (ht : t ∈ coset s P.T)
    (hw : D.rep w ∈ full (group G s P.T) t) :
    (∑ x ∈ X with D.rep w ∈ full (group G s P.T) x,
      term (roots G D x) (D.action w)) = atFixed G D w hd t := by
  let _ : Finite (fixed D w) := InfiniteCenter.fixed_finite D w hd
  let _ := Fintype.ofFinite (fixed D w)
  let Y := X.filter fun x => D.rep w ∈ full (group G s P.T) x
  have he (x) : x ∈ Y ↔ t⁻¹*x ∈ fixed D w := by
    unfold Y
    rw [← offset P D hD w ht hw,Finset.mem_filter,hX]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,relevant P D hD w hd ha h.1 h.2⟩,h.2⟩⟩
  unfold atFixed
  simp only [term,ite_eq_left hd,Finset.sum_mul]
  symm
  apply Finset.sum_bij (fun y _ => t*y.val)
  · exact fun y _ => (he _).mpr (by simp)
  · exact fun _ _ _ _ h => Subtype.ext (mul_left_cancel h)
  · exact fun x hx => ⟨⟨_,(he x).mp hx⟩,Finset.mem_univ _,mul_inv_cancel_left _ _⟩
  · exact fun _ _ => rfl

def affineWeight (hD : D.base.T = P.T) (w : D.W) : ℝ :=
  if hd : (D.action w - 1).det ≠ 0 then
    atFixed G D w hd (exists_fixed P D hD w hd).choose
  else 0

include hD in
theorem fixed_sum (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hR : Reps G s R) :
    let _ := D.finite
    WeylExchange.sum G 1 R = (componentOrder (group G s P.T) : ℝ)⁻¹ *
      ∑ w : D.W, affineWeight P D hD w := by
  intro _
  obtain ⟨X,hX⟩ := slice hf P
  rw [double_sum P D hD hr hs hf hX hR]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [affineWeight]
  split
  next hd =>
    have h := (exists_fixed P D hD w hd).choose_spec
    exact column P D hD w hd hr.1 hX h.1 h.2
  next hd => simp [term,hd]

end Langlands.Stabilization.StandardModel.SliceNormalizer
