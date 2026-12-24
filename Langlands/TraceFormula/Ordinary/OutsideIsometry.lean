import Langlands.TraceFormula.Ordinary.OutsideRankOne
import Langlands.LinearAlgebra.GMFamilyRootRestriction

/-! Isometric transport of the geometric coefficients of outside products. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical Filter Langlands.GMFamily Langlands.GMFamily.RootRestriction
open scoped Topology RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Isometry
open OutsideSplitting

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (φ : E →ₗᵢ[ℝ] F) {R T P : Finset E} {a L : Submodule ℝ E}

local notation "push" => mapSub (φ := φ)

/-- Transport of a parameter on the quotient by a Levi subspace. -/
def point (x : ↥(a ⊓ Lᗮ)) : ↥(push a ⊓ (push L)ᗮ) :=
  ⟨φ x, mem_mapSub_iff.mpr x.property.1, mem_orthogonal_mapSub_iff.mpr x.property.2⟩

theorem coord_map (a : Submodule ℝ E) (x β : E) :
    coord (push a) (φ x) (φ β) = coord a x β := by
  rw [coord, coord, coe_restrictedRoot_mapSub, res_apply_self, LinearIsometry.inner_map_map]

theorem subsystem_map (R : Finset E) (L : Submodule ℝ E) :
    subsystem (R.image φ) (push L) = (subsystem R L).image φ := by
  ext γ
  simp only [subsystem, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨β, hβ, rfl⟩, h⟩
    rw [restrictedRoot_mapSub_eq_zero_iff, res_apply_self] at h
    exact ⟨β, ⟨hβ, h⟩, rfl⟩
  · rintro ⟨β, ⟨hβ, h⟩, rfl⟩
    exact ⟨⟨β, hβ, rfl⟩, by rw [restrictedRoot_mapSub_eq_zero_iff, res_apply_self, h]⟩

theorem restrict_image (hR : IsRootSet R) : restrictRoots φ (R.image φ) = R := by
  ext β
  rw [mem_restrictRoots]
  constructor
  · rintro ⟨_, γ, hγ, rfl⟩
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
    rwa [res_apply_self]
  · intro hβ
    exact ⟨fun h => hR.1 (h ▸ hβ), φ β, Finset.mem_image_of_mem _ hβ, res_apply_self _⟩

theorem approach_map (R : Finset E) (a : Submodule ℝ E) :
    Tendsto (mapIsometry φ a) (approach R a) (approach (R.image φ) (push a)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [map_zero] using ((mapIsometry φ a).continuous.tendsto 0).mono_left
      (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change OffWalls R a (innerSL ℝ x) at hx
    intro γ hγ hne
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hγ
    rw [Ne, restrictedRoot_mapSub_eq_zero_iff, res_apply_self] at hne
    rw [restrictedRoot_mapSub, res_apply_self]
    exact (congrArg (· ≠ (0 : ℝ)) (inner_mapEquiv (φ := φ) a x (restrictedRoot a β))).mpr
      (hx β hβ hne)

theorem pull_inner (a : Submodule ℝ E) (x : a) :
    pullParam a (innerSL ℝ (mapIsometry φ a x)) = innerSL ℝ x := by
  ext y
  exact inner_mapEquiv (φ := φ) a x y

theorem wall_sum_map (hR : IsRootSet R) (a : Submodule ℝ E) (hT : T ⊆ R) (x : a) :
    cM (R.image φ) (push a) (wallProduct (push a) (T.image φ))
        (innerSL ℝ (mapIsometry φ a x)) =
      cM R a (wallProduct a T) (innerSL ℝ x) := by
  unfold cM
  rw [sum_parabolics_mapSub, restrict_image φ hR]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hs : S ⊆ restrictRoots φ (R.image φ) := by
    rw [restrict_image φ hR]
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  rw [theta_up hs, pull_inner]
  refine congrArg (· * _) ?_
  unfold wallProduct
  rw [Finset.prod_image φ.injective.injOn]
  refine Finset.prod_congr rfl fun β hβ => ?_
  have hm : φ β ∈ up φ (R.image φ) S ↔ β ∈ S := by
    rw [mem_up, res_apply_self, and_iff_right (Finset.mem_image_of_mem φ (hT hβ))]
  rw [restrictedRoot_mapSub, res_apply_self, if_congr hm rfl rfl,
    ← pullParam_apply, pull_inner]

theorem wall_map (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hR' : IsRootSet (R.image φ)) (ha' : IsLeviSpace (R.image φ) (push a)) (hT : T ⊆ R) :
    coefficient (R.image φ) (push a) (wallProduct (push a) (T.image φ)) =
      coefficient R a (wallProduct a T) := by
  apply tendsto_nhds_unique ((wallProduct_limit hR' ha' (Finset.image_mono φ hT)).comp
    (approach_map φ R a))
  exact (wallProduct_limit hR ha hT).congr' (Eventually.of_forall fun x =>
    (wall_sum_map φ hR a hT x).symm)

theorem polynomial_map (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hR' : IsRootSet (R.image φ)) (ha' : IsLeviSpace (R.image φ) (push a))
    (hL : L ∈ leviSpaces R a) (hL' : push L ∈ leviSpaces (R.image φ) (push a))
    {b : E → ℝ → ℂ} {b' : F → ℝ → ℂ} (hb : ∀ β ∈ P, b' (φ β) = b β) (x : ↥(a ⊓ Lᗮ)) :
    polynomial (R.image φ) (push a) (P.image φ) b' (push L) (point φ x) =
      polynomial R a P b L x := by
  obtain ⟨hs, hu, _⟩ := subsystem_geometry hR ha hL
  obtain ⟨hs', hu', _⟩ := subsystem_geometry hR' ha' hL'
  rw [subsystem_map] at hs' hu'
  unfold polynomial
  rw [subsystem_map, ← Finset.image_inter _ _ φ.injective, Finset.powerset_image,
    Finset.sum_image (Finset.image_injective φ.injective).injOn]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hj := Finset.mem_powerset.mp hJ
  rw [wall_map φ hs hu hs' hu' (hj.trans Finset.inter_subset_right),
    Finset.prod_image φ.injective.injOn]
  refine congrArg (· * _) (Finset.prod_congr rfl fun β hβ => ?_)
  rw [hb β (Finset.mem_inter.mp (hj hβ)).1]
  exact congrArg (b β) (coord_map φ a x β)

end Langlands.TraceFormula.Ordinary.OutsideRatios.Isometry
