import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTruncation
import Mathlib.GroupTheory.Archimedean
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The height lattice and compact unit coordinates of the split diagonal Levi -/

noncomputable section
set_option autoImplicit false

open Metric Set

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable (F : Type*) [NormedField F]

theorem mem_lattice_iff (t : ℝ) :
    t ∈ lattice F ↔ ∃ x : Fˣ, Real.log ‖(x : F)‖ = t := by
  let H : AddSubgroup ℝ :=
    { carrier := Set.range fun x : Fˣ => Real.log ‖(x : F)‖
      zero_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x * y, by simp [Real.log_mul (norm_ne_zero_iff.mpr x.ne_zero)
          (norm_ne_zero_iff.mpr y.ne_zero)]⟩
      neg_mem' := by
        rintro _ ⟨x, rfl⟩
        exact ⟨x⁻¹, by simp [Real.log_inv]⟩ }
  exact ⟨fun h => (AddSubgroup.closure_le (K := H)).mpr (Set.Subset.refl _) h,
    fun h => AddSubgroup.subset_closure h⟩

/-- Units of the ring of integers, viewed as a subgroup of the field units. -/
def normOne : Subgroup Fˣ where
  carrier := {x | ‖(x : F)‖ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change ‖(↑(x * y) : F)‖ = 1
    rw [Units.val_mul, norm_mul, show ‖(x : F)‖ = 1 from hx, show ‖(y : F)‖ = 1 from hy, one_mul]
  inv_mem' := by
    intro x hx
    change ‖(↑x⁻¹ : F)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, show ‖(x : F)‖ = 1 from hx, inv_one]

theorem isOpen_normOne [IsUltrametricDist F] : IsOpen (normOne F : Set Fˣ) := by
  change IsOpen {x : Fˣ | ‖(x : F)‖ = 1}
  simpa only [Set.preimage_ofPred_eq, Metric.sphere, dist_zero_right] using
    (IsUltrametricDist.isOpen_sphere (0 : F) (one_ne_zero : (1 : ℝ) ≠ 0)).preimage
      (Units.continuous_val : Continuous (Units.val : Fˣ → F))

/-- A uniformizer with the logarithmic normalization used in the height lattice. -/
structure Uniformizer where
  val : Fˣ
  lt_one : ‖(val : F)‖ < 1
  generates : lattice F = AddSubgroup.zmultiples (-Real.log ‖(val : F)‖)

section Existence

variable (K : Type*) [NontriviallyNormedField K] [LocallyCompactSpace K]

instance : CompactSpace (normOne K) := by
  let : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  apply (isCompact_iff_compactSpace (s := (normOne K : Set Kˣ))).mp
  rw [Units.isEmbedding_val₀.isCompact_iff]
  suffices (Units.val '' (normOne K : Set Kˣ)) = sphere (0 : K) 1 by
    rw [this]
    exact isCompact_sphere _ _
  ext x
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro h
    have hx : x ≠ 0 := by intro hx; simp [hx] at h
    exact ⟨Units.mk0 x hx, h, rfl⟩

/-- A largest absolute value strictly below one gives a generator at every finite place. -/
theorem nonempty_uniformizer [IsUltrametricDist K] : Nonempty (Uniformizer K) := by
  let : ProperSpace K := ProperSpace.of_locallyCompactSpace K
  have hc : IsCompact (ball (0 : K) 1) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (IsUltrametricDist.isClosed_ball _ _) ball_subset_closedBall
  obtain ⟨a, ha, ha'⟩ := NormedField.exists_norm_lt_one K
  have haB : a ∈ ball (0 : K) 1 := by simpa using ha'
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn ⟨a, haB⟩ continuous_norm.continuousOn
  have hp0 : 0 < ‖p‖ := ha.trans_le (hmax haB)
  have hp1 : ‖p‖ < 1 := by simpa using hp
  let ϖ := Units.mk0 p (norm_pos_iff.mp hp0)
  refine ⟨ϖ, hp1, ?_⟩
  change lattice K = AddSubgroup.zmultiples (-Real.log ‖p‖)
  symm
  apply AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos
  refine ⟨⟨(lattice K).neg_mem ((mem_lattice_iff K _).mpr ⟨ϖ, rfl⟩),
    neg_pos.mpr (Real.log_neg hp0 hp1)⟩, ?_⟩
  rintro t ⟨ht, ht0⟩
  obtain ⟨x, hx⟩ := (mem_lattice_iff K _).mp ((lattice K).neg_mem ht)
  have hx0 : 0 < ‖(x : K)‖ := norm_pos_iff.mpr x.ne_zero
  have hx1 : ‖(x : K)‖ < 1 := (Real.log_neg_iff hx0).mp (hx ▸ neg_neg_of_pos ht0)
  have hle : ‖(x : K)‖ ≤ ‖p‖ := hmax (by simpa using hx1)
  have := Real.log_le_log hx0 hle
  linarith

end Existence

namespace Uniformizer

variable {F} (π : Uniformizer F)

def step : ℝ := -Real.log ‖(π.val : F)‖

theorem step_pos : 0 < π.step :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr π.val.ne_zero) π.lt_one)

private theorem exists_ord (x : Fˣ) :
    ∃ n : ℤ, Real.log ‖(x : F)‖ = -(n : ℝ) * π.step := by
  have h := (mem_lattice_iff F _).mpr ⟨x, rfl⟩
  rw [π.generates, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨-n, by simpa [step, zsmul_eq_mul] using hn.symm⟩

/-- Integer order, positive on the uniformizer. -/
def ord (x : Fˣ) : ℤ := (π.exists_ord x).choose

theorem log_norm (x : Fˣ) :
    Real.log ‖(x : F)‖ = -(π.ord x : ℝ) * π.step := (π.exists_ord x).choose_spec

theorem ord_eq (x : Fˣ) (n : ℤ) (h : Real.log ‖(x : F)‖ = -(n : ℝ) * π.step) :
    π.ord x = n := by
  have he := neg_injective (mul_right_cancel₀ π.step_pos.ne' ((π.log_norm x).symm.trans h))
  exact_mod_cast he

theorem ord_mul (x y : Fˣ) : π.ord (x * y) = π.ord x + π.ord y := by
  apply π.ord_eq
  rw [Units.val_mul, norm_mul, Real.log_mul (by simp) (by simp), π.log_norm x, π.log_norm y,
    Int.cast_add]
  ring

theorem ord_zpow (n : ℤ) : π.ord (π.val ^ n) = n := by
  apply π.ord_eq
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow, step]
  ring

theorem ord_normOne (u : normOne F) : π.ord u.val = 0 := by
  apply π.ord_eq
  rw [show ‖(u.val : F)‖ = 1 from u.property]
  simp

def unitPart (x : Fˣ) : normOne F :=
  ⟨π.val ^ (-π.ord x) * x, by
    let y := π.val ^ (-π.ord x) * x
    have hy : π.ord y = 0 := by unfold y; rw [π.ord_mul, π.ord_zpow, neg_add_cancel]
    change ‖(y : F)‖ = 1
    rw [← Real.exp_log (norm_pos_iff.mpr y.ne_zero), π.log_norm y, hy]
    simp⟩

variable [IsUltrametricDist F]

theorem continuous_ord : Continuous π.ord := by
  rw [continuous_iff_continuousAt]
  intro x
  have ho := (IsUltrametricDist.isOpen_sphere (0 : F) (norm_ne_zero_iff.mpr x.ne_zero)).preimage
    (Units.continuous_val : Continuous (Units.val : Fˣ → F))
  apply (continuousAt_const (y := π.ord x)).congr
  filter_upwards [ho.mem_nhds (show x ∈ _ by simp)] with y hy
  have h : ‖(y : F)‖ = ‖(x : F)‖ := by simpa using hy
  exact (π.ord_eq y (π.ord x) (by rw [h, π.log_norm x])).symm

/-- The lattice section and compact kernel give product coordinates on the field units. -/
def split : Multiplicative ℤ × normOne F ≃ₜ* Fˣ where
  toFun p := π.val ^ p.1.toAdd * p.2.val
  invFun x := (Multiplicative.ofAdd (π.ord x), π.unitPart x)
  left_inv := by
    rintro ⟨n, u⟩
    simp only [unitPart, π.ord_mul, π.ord_zpow, π.ord_normOne, add_zero, zpow_neg,
      inv_mul_cancel_left, ofAdd_toAdd, Subtype.coe_eta]
  right_inv := by
    intro x
    simp [unitPart]
  map_mul' := by
    intro x y
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add,
      Subgroup.coe_mul]
    ac_rfl
  continuous_toFun := ((continuous_of_discreteTopology
    (f := fun n : Multiplicative ℤ => π.val ^ n.toAdd)).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    have h : Continuous (fun x => π.val ^ (-π.ord x)) :=
      (continuous_of_discreteTopology (f := fun n : ℤ => π.val ^ (-n))).comp π.continuous_ord
    exact ((continuous_of_discreteTopology (f := Multiplicative.ofAdd)).comp π.continuous_ord).prodMk
      ((h.mul continuous_id).subtype_mk _)

end Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
