import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalCharacters
import Langlands.TraceFormula.Ordinary.LocalTrace.LatticeCentralTrace

/-! # Central Schwartz tests on the diagonal Levi of SL₂ -/

noncomputable section
set_option autoImplicit false

open Langlands.HarishChandraSchwartz Langlands.HarmonicAnalysis.TorusFourier
open scoped Pointwise Classical

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  (π : Uniformizer F)

/-- The absolute height in units of the lattice spacing. -/
def length (x : diagonal F) : ℝ := |((π.diagonalSplit.symm x).1.toAdd : ℝ)|

theorem length_point (n : ℤ) (u : normOne F) : π.length (π.point n u) = |(n : ℝ)| := by
  rw [length, point, ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem length_eq (x : diagonal F) : π.length x = |height F x| / π.step := by
  obtain ⟨n, u, rfl⟩ := π.point_surjective x
  rw [π.length_point, π.height_point, abs_mul, abs_neg, abs_of_pos π.step_pos,
    mul_div_cancel_right₀ _ π.step_pos.ne']

theorem continuous_length : Continuous π.length :=
  (continuous_of_discreteTopology (f := fun n : Multiplicative ℤ => |(n.toAdd : ℝ)|)).comp
    π.diagonalSplit.symm.continuous.fst

theorem length_nonneg (x : diagonal F) : 0 ≤ π.length x := abs_nonneg _

theorem length_units (u v : normOne F) (x : diagonal F) :
    π.length (π.embedUnits u * x * π.embedUnits v) = π.length x := by
  obtain ⟨n, w, rfl⟩ := π.point_surjective x
  change π.length (π.point 0 u * π.point n w * π.point 0 v) = _
  rw [← π.point_mul, ← π.point_mul, π.length_point, π.length_point, zero_add, add_zero]

/-- The image of the central subgroup of compact units in the matrix subgroup. -/
def central (Z : Subgroup (normOne F)) : Subgroup (diagonal F) :=
  Z.map π.embedUnits.toMonoidHom

variable (Z : Subgroup (normOne F))

theorem central_le : π.central Z ≤ Subgroup.center (diagonal F) := by
  intro x _
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨a, rfl⟩ := (diagonalEquiv (F := F)).surjective x
  obtain ⟨b, rfl⟩ := (diagonalEquiv (F := F)).surjective y
  rw [← map_mul, ← map_mul, mul_comm]

instance : (π.central Z).Normal := Subgroup.normal_of_le_center (π.central_le Z)

theorem length_central (c : π.central Z) (x : diagonal F) :
    π.length (c.val * x) = π.length x := by
  obtain ⟨u, _, h⟩ := c.property
  change π.embedUnits u = c.val at h
  simpa [h] using π.length_units u 1 x

def includeCentral : Z →* π.central Z :=
  (π.embedUnits.toMonoidHom.comp Z.subtype).codRestrict (π.central Z)
    (fun c => ⟨c.val, c.property, rfl⟩)

theorem continuous_includeCentral : Continuous (π.includeCentral Z) :=
  (π.embedUnits.continuous.comp continuous_subtype_val).subtype_mk _

theorem isOpen_embedUnits : IsOpen (Set.range π.embedUnits) := by
  have h : Set.range π.embedUnits =
      (fun x => (π.diagonalSplit.symm x).1) ⁻¹' {1} := by
    ext x
    obtain ⟨n, u, rfl⟩ := π.point_surjective x
    constructor
    · rintro ⟨v, hv⟩
      rw [← hv]
      change (π.diagonalSplit.symm (π.diagonalSplit (1, v))).1 = 1
      rw [ContinuousMulEquiv.symm_apply_apply]
    · intro hn
      change (π.diagonalSplit.symm (π.diagonalSplit (Multiplicative.ofAdd n, u))).1 = 1 at hn
      rw [ContinuousMulEquiv.symm_apply_apply] at hn
      change Multiplicative.ofAdd n = 1 at hn
      exact ⟨u, by unfold point; rw [hn]; rfl⟩
  rw [h]
  exact (isOpen_discrete _).preimage π.diagonalSplit.symm.continuous.fst

variable [LocallyCompactSpace F]

def compactUnits : CompactOpenSubgroup (diagonal F) :=
  ⟨⟨π.embedUnits.toMonoidHom.range, π.isOpen_embedUnits⟩, isCompact_range π.embedUnits.continuous⟩

theorem length_sublevel (N : ℝ) :
    ∃ C : Set (diagonal F), IsCompact C ∧
      {x | π.length x ≤ N} ⊆ (π.central Z : Set (diagonal F)) * C := by
  let I := Set.Icc (-⌈N⌉) ⌈N⌉
  refine ⟨⋃ n ∈ I, Set.range (π.point n), (Set.finite_Icc _ _).isCompact_biUnion
    (fun n _ => isCompact_range (π.continuous_point n)), ?_⟩
  intro x hx
  obtain ⟨n, u, rfl⟩ := π.point_surjective x
  change π.length (π.point n u) ≤ N at hx
  rw [π.length_point] at hx
  have hn := abs_le.mp (hx.trans (Int.le_ceil N))
  have hn' : n ∈ I := by
    change -⌈N⌉ ≤ n ∧ n ≤ ⌈N⌉
    exact_mod_cast hn
  exact ⟨1, (π.central Z).one_mem, _, Set.mem_biUnion hn' ⟨u, rfl⟩, one_mul _⟩

variable {Z}

/-- The usual torus Schwartz model with `Ξ = 1`. -/
abbrev Schwartz (ζ : π.central Z →* Circle) :=
  CentralSchwartz (fun _ => 1) π.length (π.central Z) ζ

variable {ζ : π.central Z →* Circle}

theorem schwartz_level (f : π.Schwartz ζ) :
    ∃ K : CompactOpenSubgroup (diagonal F),
      IsBiInvariant K.toSubgroup f ∧ ∀ r, nu (fun _ => 1) π.length r f < ⊤ := by
  have : Nonempty (CompactOpenSubgroup (diagonal F)) := ⟨π.compactUnits⟩
  obtain ⟨K, hK⟩ := CentralSchwartz.mem_submodule_iff.mp f.coe_mem
  exact ⟨K, hK.1⟩

theorem schwartz_bound (f : π.Schwartz ζ) (n : ℤ) (u : normOne F) :
    ‖f (π.point n u)‖ ≤ (nu (fun _ => 1) π.length 2 f).toReal * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  obtain ⟨_, _, hf⟩ := π.schwartz_level f
  have h := norm_le_of_nu (fun _ => zero_lt_one) π.length_nonneg (hf 2).ne (π.point n u)
  rwa [π.length_point, one_mul, Real.rpow_neg (by positivity), Real.rpow_two] at h

/-- Restriction to each compact slice with the character pulled back to compact units. -/
def slices (f : π.Schwartz ζ) :
    LatticeTorus.Test Unit Z (ζ.comp (π.includeCentral Z)) where
  slice n := {
    val := fun u => f (π.point (n ()) u)
    continuous := by
      obtain ⟨K, hK, _⟩ := π.schwartz_level f
      exact (hK.isLocallyConstant (K := K)).continuous.comp (π.continuous_point _)
    equivariant := by
      intro c u
      have h := f.isEquivariant (π.includeCentral Z c) (π.point (n ()) u)
      change f (π.point 0 c.val * π.point (n ()) u) = _ at h
      rw [← π.point_mul, zero_add] at h
      exact h }
  bound := by
    refine ⟨fun n => (nu (fun _ => 1) π.length 2 f).toReal * ((1 + |(n () : ℝ)|) ^ 2)⁻¹,
      ?_, fun n u => π.schwartz_bound f (n ()) u⟩
    apply Summable.mul_left
    simpa using (summable_prod_one_add_abs_sq_inv (J := Unit))

section Hecke

instance : LocallyCompactSpace (diagonal F) :=
  (diagonalEquiv (F := F)).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : TotallyDisconnectedSpace (diagonal F) :=
  (Units.isEmbedding_val₀.comp
    (diagonalEquiv (F := F)).symm.toHomeomorph.isEmbedding).isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)

variable {ω : Hecke.SmoothUnitaryCharacter (π.central Z)}

def heckeInclusion : NonarchimedeanHecke (π.central Z) ω →ₗ[ℂ] π.Schwartz ω.toMonoidHom :=
  NonarchimedeanHecke.toCentralSchwartz (π.central_le Z) continuous_const (fun _ => zero_lt_one)
    π.continuous_length π.length_nonneg (fun _ _ => rfl) (π.length_central Z)

theorem continuous_heckeInclusion : Continuous (π.heckeInclusion (ω := ω)) :=
  NonarchimedeanHecke.continuous_toCentralSchwartz _ _ _ _ _ _ _

theorem hecke_injective : Function.Injective (π.heckeInclusion (ω := ω)) :=
  NonarchimedeanHecke.injective_toCentralSchwartz _ _ _ _ _ _ _

theorem hecke_dense : DenseRange (π.heckeInclusion (ω := ω)) := by
  apply NonarchimedeanHecke.denseRange_toCentralSchwartz _ _ _ _ _ _ _ π.compactUnits
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ x
    exact π.length_units u v x
  · exact π.length_sublevel Z

end Hecke

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
