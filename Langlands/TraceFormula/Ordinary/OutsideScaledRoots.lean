import Langlands.TraceFormula.Ordinary.OutsideSupport

/-! # Products indexed by distinct scaled restrictions of roots -/

noncomputable section
set_option autoImplicit false
open Classical Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

/-- Change the imaginary coordinate without changing the meromorphic function. -/
def PartialL.rescale (f : PartialL) (k : ℝ) (hk : 0 < k) : PartialL :=
  { f with scale := f.scale * k, hs := mul_ne_zero f.hs hk.ne' }

theorem PartialL.rescale_line (f : PartialL) (k : ℝ) (hk : 0 < k) (s : ℂ) (t : ℝ) :
    (f.rescale k hk).line s t = f.line s (k * t) := by
  simp [PartialL.line, rescale, mul_assoc]

theorem PartialL.reflect_rescale_line (f : PartialL) (k : ℝ) (hk : 0 < k) (s : ℂ) (t : ℝ) :
    (f.rescale k hk).reflect.line s t = f.reflect.line s (k * t) := by
  simp [PartialL.line, rescale, reflect, mul_assoc]

namespace Chamber
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P S T : Finset E} {k : E → ℝ}

/-- The restriction, with the factor converting a root coordinate to a weight coordinate. -/
def scaledRoot (a : Submodule ℝ E) (k : E → ℝ) (β : E) : a := k β • restrictedRoot a β

theorem exists_representatives (a : Submodule ℝ E) (k : E → ℝ) (P : Finset E) :
    ∃ S : Finset E, S ⊆ P ∧ Set.InjOn (scaledRoot a k) S ∧
      S.image (scaledRoot a k) = P.image (scaledRoot a k) := by
  obtain ⟨S, hS, hi, he⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (P : Set E)
    (P.image (scaledRoot a k)) (f := scaledRoot a k) (by
      intro w hw
      exact Finset.mem_image.mp hw)
  exact ⟨S, fun _ hb => hS hb, hi, he⟩

/-- Pull back the weight products with their coordinate change. -/
def pull (hk : ∀ β, 0 < k β) (f : a → PartialL) (β : E) : PartialL :=
  (f (scaledRoot a k β)).rescale (k β) (hk β)

theorem scaledRoot_active (hk : ∀ β, 0 < k β) (hle : L ≤ a) {β : E} (hβ : β ∈ R) :
    (scaledRoot a k β : E) ∈ Lᗮ ↔ β ∈ subsystem R L := by
  change k β • (restrictedRoot a β : E) ∈ Lᗮ ↔ _
  rw [Lᗮ.smul_mem_iff (hk β).ne']
  refine ⟨fun h => Finset.mem_filter.mpr ⟨hβ, ?_⟩, active_mem hle⟩
  apply (restrictedRoot_eq_zero_iff_forall_inner L β).mpr
  intro y hy
  rw [← inner_restrictedRoot (hle hy)]
  exact (L.mem_orthogonal' _).mp h y hy

theorem image_active (hk : ∀ β, 0 < k β) (hle : L ≤ a) (hS : S ⊆ R) :
    (S ∩ subsystem R L).image (scaledRoot a k) =
      (S.image (scaledRoot a k)).filter fun w : a => (w : E) ∈ Lᗮ := by
  ext w
  constructor
  · intro h
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hb, hr⟩ := Finset.mem_inter.mp hβ
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hb,
      (scaledRoot_active hk hle (hS hb)).mpr hr⟩
  · intro h
    obtain ⟨hw, hh⟩ := Finset.mem_filter.mp h
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr
      ⟨hβ, (scaledRoot_active hk hle (hS hβ)).mp hh⟩)

theorem scaledRoot_pos (hk : ∀ β, 0 < k β) {y : E} (hy : y ∈ a) {β : E} (hβ : β ∈ R) :
    β ∈ posSet R y ↔ 0 < ⟪(scaledRoot a k β : E), y⟫ := by
  rw [mem_posSet, and_iff_right hβ]
  change 0 < ⟪β, y⟫ ↔ 0 < ⟪k β • (restrictedRoot a β : E), y⟫
  rw [real_inner_smul_left, inner_restrictedRoot hy, mul_pos_iff_of_pos_left (hk β)]

/-- Reindex the chamber value by the image, counting each weight space once. -/
theorem value_image (hk : ∀ β, 0 < k β) (hS : S ⊆ R) (hi : Set.InjOn (scaledRoot a k) S)
    {y : E} (hy : y ∈ a) (f : a → PartialL) {t : E → ℝ} {u : a → ℝ}
    (hu : ∀ β, u (scaledRoot a k β) = k β * t β) (s : ℂ) :
    value S (select (posSet R y) (pull hk f) (fun β => (pull hk f β).reflect)) t s =
      value (S.image (scaledRoot a k)) (select ((S.image (scaledRoot a k)).filter
        (fun w => 0 < ⟪(w : E), y⟫)) f (fun w => (f w).reflect)) u s := by
  unfold value
  rw [Finset.prod_image hi]
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hm := Finset.mem_image_of_mem (scaledRoot a k) hβ
  simp only [select, Finset.mem_filter, and_iff_right hm, scaledRoot_pos hk hy (hS hβ),
    hu, pull]
  split
  · rw [PartialL.rescale_line]
    rfl
  · rw [PartialL.reflect_rescale_line]
    rfl

/-- Changing representatives preserves each term of the Levi chamber sum. -/
theorem halfShift_image (hk : ∀ β, 0 < k β) (hle : L ≤ a) (hS : S ⊆ R) (hT : T ⊆ R)
    (hi : Set.InjOn (scaledRoot a k) S) (hj : Set.InjOn (scaledRoot a k) T)
    (he : S.image (scaledRoot a k) = T.image (scaledRoot a k))
    {Q : Finset E} (hQ : Q ∈ parabolics (subsystem R L) a) (f : a → PartialL)
    (x : E) (Λ : StrongDual ℝ a) :
    halfShift a (S ∩ subsystem R L) (pull hk f) (fun β => (pull hk f β).reflect) x Q Λ =
    halfShift a (T ∩ subsystem R L) (pull hk f) (fun β => (pull hk f β).reflect) x Q Λ := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hQ
  have he' : (S ∩ subsystem R L).image (scaledRoot a k) =
      (T ∩ subsystem R L).image (scaledRoot a k) := by
    rw [image_active hk hle hS, image_active hk hle hT, he]
  have hv {t : E → ℝ} {u : a → ℝ} (hu : ∀ β, u (scaledRoot a k β) = k β * t β) (s : ℂ) :
      value (S ∩ subsystem R L) (select (posSet (subsystem R L) y) (pull hk f)
        (fun β => (pull hk f β).reflect)) t s =
      value (T ∩ subsystem R L) (select (posSet (subsystem R L) y) (pull hk f)
        (fun β => (pull hk f β).reflect)) t s := by
    have his : Set.InjOn (scaledRoot a k) ↑(S ∩ subsystem R L) :=
      hi.mono (fun _ h => (Finset.mem_inter.mp h).1)
    have hjt : Set.InjOn (scaledRoot a k) ↑(T ∩ subsystem R L) :=
      hj.mono (fun _ h => (Finset.mem_inter.mp h).1)
    rw [value_image hk Finset.inter_subset_right his hy.1 f hu,
      value_image hk Finset.inter_subset_right hjt hy.1 f hu, he']
  have hx (β : E) : ⟪(scaledRoot a k β : E), x⟫ = k β * coord a x β :=
    real_inner_smul_left _ _ _
  have hx' (β : E) : ⟪(scaledRoot a k β : E), x⟫ + Λ (scaledRoot a k β) / 2 =
      k β * (coord a x β + Λ (restrictedRoot a β) / 2) := by
    rw [hx, scaledRoot, map_smul, smul_eq_mul, mul_add, mul_div_assoc]
  simp only [halfShift, ratio, hv (u := fun w => ⟪(w : E), x⟫) (t := coord a x) hx,
    hv (u := fun w => ⟪(w : E), x⟫ + Λ w / 2)
      (t := fun β => coord a x β + Λ (restrictedRoot a β) / 2) hx']

end Chamber
end Langlands.TraceFormula.Ordinary.OutsideRatios
