import Langlands.TraceFormula.Ordinary.Multiplicity

/-! # The continuous central character of an irreducible unitary class -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary

open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open TwistedDiscrete L2Factorization IsotypicTrace

variable {H : Type*} [Group H] [TopologicalSpace H] {Z : Subgroup H}

namespace UnitaryModel

variable (M : UnitaryModel H)

private theorem scalar (hZ : Z ≤ Subgroup.center H) (z : Z) :
    ∃ c : ℂ, ∀ x : M.P.space, M.act z.val x = c • x := by
  let A := restrictAction (boundedAction M.ρ M.isometry) M.P.space
    (M.P.invariant M.isometry)
  have hc : ∀ g x, A z.val (A g x) = A g (A z.val x) := by
    intro g x
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hZ z.property) g]
  obtain ⟨c, h⟩ := boundedIntertwiners_self_eq_smul (boundedAction M.ρ M.isometry)
    M.P.space (M.P.invariant M.isometry) (boundedAction_inner M.isometry)
    (M.P.minimal M.isometry) M.P.point M.P.norm_point ⟨A z.val, hc⟩
  exact ⟨c, fun x => DFunLike.congr_fun h x⟩

theorem exists_character (hZ : Z ≤ Subgroup.center H) :
    ∃ χ : Z →* Circle, M.HasCharacter χ := by
  choose c hc using M.scalar hZ
  have hn (z : Z) : ‖c z‖ = 1 := by
    have h : ‖M.act z.val M.P.point‖ = ‖M.P.point‖ := M.isometry _ _
    rw [hc, norm_smul, M.P.norm_point, mul_one] at h
    exact h
  have hp : M.P.point ≠ 0 := norm_ne_zero_iff.mp (by rw [M.P.norm_point]; exact one_ne_zero)
  refine ⟨{ toFun := fun z => ⟨c z, mem_sphere_zero_iff_norm.mpr (hn z)⟩
            map_one' := ?_
            map_mul' := ?_ }, hc⟩
  · apply Subtype.ext
    change c 1 = (1 : ℂ)
    apply smul_left_injective ℂ hp
    dsimp only
    rw [← hc, one_smul]
    apply Subtype.ext
    change M.ρ 1 M.P.point.val = _
    rw [map_one]
    rfl
  · intro z w
    apply Subtype.ext
    change c (z * w) = c z * c w
    apply smul_left_injective ℂ hp
    dsimp only
    rw [mul_smul, ← hc, ← hc, ← hc]
    apply Subtype.ext
    change M.ρ (z.val * w.val) M.P.point.val = M.ρ z.val (M.ρ w.val M.P.point.val)
    rw [map_mul]
    rfl

theorem continuous_character {χ : Z →* Circle} (h : M.HasCharacter χ) : Continuous χ := by
  have he : (fun z : Z => (χ z : ℂ)) =
      fun z => inner ℂ M.P.point.val (M.ρ z.val M.P.point.val) := by
    funext z
    rw [(M.hasCharacter_iff χ).mp h z _ M.P.point.property, inner_smul_right,
      inner_self_eq_norm_sq_to_K, show ‖M.P.point.val‖ = 1 from M.P.norm_point]
    simp
  apply continuous_induced_rng.mpr
  change Continuous (fun z : Z => (χ z : ℂ))
  rw [he]
  exact continuous_const.inner ((M.continuous _).comp continuous_subtype_val)

theorem character_eq_one {χ : Z →* Circle} (h : M.HasCharacter χ) (z : Z)
    (hz : ∀ x, M.ρ z.val x = x) : χ z = 1 := by
  have hp : M.P.point ≠ 0 := norm_ne_zero_iff.mp (by rw [M.P.norm_point]; exact one_ne_zero)
  apply Circle.coe_eq_one.mp
  apply smul_left_injective ℂ hp
  dsimp only
  rw [← h, one_smul]
  exact Subtype.ext (hz _)

end UnitaryModel

namespace UnitaryClass

variable (π : UnitaryClass H) (hZ : Z ≤ Subgroup.center H)

/-- The unique scalar action of the given central subgroup. -/
def centralCharacter : Z →* Circle := (π.model.exists_character hZ).choose

theorem has_centralCharacter : π.HasCharacter (π.centralCharacter hZ) :=
  (π.model.exists_character hZ).choose_spec

theorem centralCharacter_eq_iff (ζ : Z →* Circle) :
    π.centralCharacter hZ = ζ ↔ π.HasCharacter ζ :=
  ⟨fun h => h ▸ π.has_centralCharacter hZ,
    π.model.character_unique (π.has_centralCharacter hZ)⟩

theorem continuous_centralCharacter : Continuous (π.centralCharacter hZ) :=
  π.model.continuous_character (π.has_centralCharacter hZ)

end UnitaryClass

end Langlands.TraceFormula.Ordinary
