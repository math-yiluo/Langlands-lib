import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRadialIntegral
import Langlands.TraceFormula.Ordinary.Nonarchimedean
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Completeness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.L2

/-! # Central Schwartz tests in Cartan coordinates for SL₂ -/

noncomputable section

open Matrix MeasureTheory Langlands.HarishChandraSchwartz
open scoped Pointwise Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- The standard integral subgroup as a compact open subgroup. -/
def compactIntegral [LocallyCompactSpace F] : CompactOpenSubgroup G :=
  ⟨⟨integral F, by
      change IsOpen (integral F : Set G)
      rw [← truncationSet_zero]
      exact (isClopen_truncationSet _).isOpen⟩,
    isCompact_integral⟩

theorem totallyDisconnected_group : TotallyDisconnectedSpace G := by
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) F) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → F))
  exact SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

namespace Uniformizer

variable (π : Uniformizer F)

/-- The Cartan level as a real-valued length. -/
def cartanLength (x : G) : ℝ := π.cartanLevel x

theorem cartanLength_nonneg (x : G) : 0 ≤ π.cartanLength x := Nat.cast_nonneg _

theorem cartanLevel_integral {u v : G} (hu : u ∈ integral F) (hv : v ∈ integral F) (x : G) :
    π.cartanLevel (u * x * v) = π.cartanLevel x := by
  have he (n : ℕ) : π.cartanLevel (u * x * v) ≤ n ↔ π.cartanLevel x ≤ n := by
    rw [π.cartanLevel_le, π.cartanLevel_le, π.mem_cartanBall, π.mem_cartanBall,
      cartanRadius_mul_right _ hv, cartanRadius_mul_left _ hu]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem continuous_cartanLevel : Continuous π.cartanLevel := by
  rw [continuous_iff_continuousAt]
  intro x
  have ho : IsOpen (integral F : Set G) := by
    rw [← truncationSet_zero]
    exact (isClopen_truncationSet _).isOpen
  have h : ∀ᶠ y : G in 𝓝 x, x⁻¹ * y ∈ integral F :=
    (show Continuous (fun y : G => x⁻¹ * y) by fun_prop).continuousAt.eventually
      (ho.eventually_mem (by simp))
  refine (show ContinuousAt (fun _ : G => π.cartanLevel x) x from continuousAt_const).congr ?_
  filter_upwards [h] with y hy
  simpa using (π.cartanLevel_integral (integral F).one_mem hy x).symm

theorem continuous_cartanLength : Continuous π.cartanLength :=
  (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).comp π.continuous_cartanLevel

variable [LocallyCompactSpace F]

/-- The field factor in the Cartan decay bound, with polynomial factors left to the seminorms. -/
def cartanWeight (x : G) : ℝ := normalizedAbs F ((π.val : F) ^ π.cartanLevel x)

theorem continuous_cartanWeight : Continuous π.cartanWeight :=
  (continuous_of_discreteTopology (f := fun n : ℕ => normalizedAbs F ((π.val : F)^n))).comp
    π.continuous_cartanLevel

theorem cartanWeight_pos (x : G) : 0 < π.cartanWeight x := by
  exact ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr (haarScale_ne_zero
    (pow_ne_zero (π.cartanLevel x) π.val.ne_zero)))

/-- Central Schwartz tests with the Cartan field factor and level as weights. -/
abbrev GroupSchwartz (ζ : Subgroup.center G →* Circle) :=
  CentralSchwartz π.cartanWeight π.cartanLength (Subgroup.center G) ζ

variable {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}

/-- The ambient seminorm restricted to the prescribed central character. -/
def groupSeminorm (r : ℕ) : Seminorm ℂ (π.GroupSchwartz ζ) :=
  (Space.seminorm π.cartanWeight π.cartanLength r).comp CentralSchwartz.toSpace

theorem continuous_groupSeminorm (r : ℕ) : Continuous (π.groupSeminorm (ζ := ζ) r) :=
  (Space.continuous_seminorm (Ξ := π.cartanWeight) (σ := π.cartanLength) r).comp
    CentralSchwartz.continuous_toSpace

theorem continuous_groupSchwartz (f : π.GroupSchwartz ζ) : Continuous (f : G → ℂ) := by
  have : Nonempty (CompactOpenSubgroup G) := ⟨compactIntegral⟩
  exact Space.continuous (CentralSchwartz.toSpace f)

theorem norm_groupSchwartz_le (f : π.GroupSchwartz ζ) (r : ℕ) (x : G) :
    ‖f x‖ ≤ π.groupSeminorm r f * π.radialDecay r x := by
  have h := norm_le_of_nu π.cartanWeight_pos π.cartanLength_nonneg
    (Space.nu_ne_top (CentralSchwartz.toSpace f) r) x
  rw [Real.rpow_neg (by have := π.cartanLength_nonneg x; positivity), Real.rpow_natCast,
    add_comm (1 : ℝ)] at h
  rw [radialDecay, radialCoeff, one_div]
  exact h

section Hecke

attribute [local instance] locallyCompact_group totallyDisconnected_group

variable {ω : Hecke.SmoothUnitaryCharacter (Subgroup.center (SpecialLinearGroup (Fin 2) F))}

omit [LocallyCompactSpace F] in
private theorem cartanLevel_center (z : Subgroup.center G) (x : G) :
    π.cartanLevel (z.val * x) = π.cartanLevel x := by
  simpa using π.cartanLevel_integral (center_le_integral z.property) (integral F).one_mem x

/-- Inclusion of central Hecke tests in the group Cartan model. -/
def groupHeckeInclusion : NonarchimedeanHecke (Subgroup.center G) ω →ₗ[ℂ] π.GroupSchwartz ω.toMonoidHom :=
  NonarchimedeanHecke.toCentralSchwartz le_rfl π.continuous_cartanWeight π.cartanWeight_pos
    π.continuous_cartanLength π.cartanLength_nonneg
    (fun z x => by rw [cartanWeight, π.cartanLevel_center, cartanWeight])
    (fun z x => by rw [cartanLength, π.cartanLevel_center, cartanLength])

theorem continuous_groupHeckeInclusion : Continuous (π.groupHeckeInclusion (ω := ω)) :=
  NonarchimedeanHecke.continuous_toCentralSchwartz _ _ _ _ _ _ _

theorem groupHeckeInclusion_apply (f : NonarchimedeanHecke (Subgroup.center G) ω) (x : G) :
    π.groupHeckeInclusion f x = f x := rfl

theorem groupHecke_dense : DenseRange (π.groupHeckeInclusion (ω := ω)) := by
  apply NonarchimedeanHecke.denseRange_toCentralSchwartz _ _ _ _ _ _ _ compactIntegral
  · intro u hu v hv x
    exact congrArg Nat.cast (π.cartanLevel_integral hu hv x)
  · intro N
    refine ⟨π.cartanBall ⌈N⌉₊, π.isCompact_cartanBall _, ?_⟩
    intro x hx
    have h : (π.cartanLevel x : ℝ) ≤ (⌈N⌉₊ : ℝ) := le_trans hx (Nat.le_ceil N)
    exact ⟨1, (Subgroup.center G).one_mem, x, π.cartanLevel_le.mp (by exact_mod_cast h), one_mul _⟩

end Hecke

end Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
