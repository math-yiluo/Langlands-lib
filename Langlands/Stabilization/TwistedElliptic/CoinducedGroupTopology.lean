import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Compact

/-! # The group topology coinduced by a homomorphism from a topological group

Let `f : X →* G` be a homomorphism from a topological group to a commutative group.
In the finest group topology on `G` making `f` continuous, the images of the
neighbourhoods of `1` in `X` form a neighbourhood basis at `1` in `G`. -/

noncomputable section

open Set Filter Topology
open scoped Pointwise

namespace Langlands.Stabilization.TwistedElliptic

namespace CoinducedGroupTopology

section Universal

variable {X G H : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- A homomorphism out of a group carrying the coinduced group topology of a map `f`
is continuous as soon as its composite with `f` is. -/
theorem continuous_of_continuous_comp (f : X → G)
    (h : ‹TopologicalSpace G› = (GroupTopology.coinduced f).toTopologicalSpace)
    (φ : G →* H) (hφ : Continuous (φ ∘ f)) : Continuous φ := by
  subst h
  let b : GroupTopology G :=
    { toTopologicalSpace := TopologicalSpace.induced φ ‹_›
      toIsTopologicalGroup := isTopologicalGroup_induced φ }
  have hb : GroupTopology.coinduced f ≤ b := by
    refine sInf_le ?_
    change TopologicalSpace.coinduced f _ ≤ TopologicalSpace.induced φ _
    rw [← continuous_iff_coinduced_le, continuous_induced_rng]
    exact hφ
  exact continuous_iff_le_induced.mpr hb

/-- The map itself is continuous for the coinduced group topology. -/
theorem continuous_map (f : X → G)
    (h : ‹TopologicalSpace G› = (GroupTopology.coinduced f).toTopologicalSpace) :
    Continuous f := by
  subst h
  exact GroupTopology.coinduced_continuous f

end Universal

variable {X G : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [CommGroup G]

/-- The images of the neighbourhoods of `1` form a group filter basis. -/
@[instance_reducible]
def imageBasis (f : X →* G) : GroupFilterBasis G :=
  groupFilterBasisOfComm ((fun U => f '' U) '' {U | U ∈ 𝓝 (1 : X)})
    ⟨f '' univ, univ, univ_mem, rfl⟩
    (by
      rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
      exact ⟨f '' (U ∩ V), ⟨U ∩ V, inter_mem hU hV, rfl⟩,
        subset_inter (image_mono inter_subset_left) (image_mono inter_subset_right)⟩)
    (by
      rintro _ ⟨U, hU, rfl⟩
      exact ⟨1, mem_of_mem_nhds hU, map_one f⟩)
    (by
      rintro _ ⟨U, hU, rfl⟩
      obtain ⟨V, hV, hVU⟩ := exists_nhds_one_split hU
      refine ⟨f '' V, ⟨V, hV, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a * b, hVU a ha b hb, map_mul f a b⟩)
    (by
      rintro _ ⟨U, hU, rfl⟩
      refine ⟨f '' U⁻¹, ⟨U⁻¹, inv_mem_nhds_one X hU, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a⁻¹, ha, map_inv f a⟩)

theorem imageBasis_filter (f : X →* G) :
    (imageBasis f).toFilterBasis.filter = map f (𝓝 1) := by
  ext s
  rw [FilterBasis.mem_filter_iff, mem_map]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, hs⟩
    exact mem_of_superset hU (image_subset_iff.mp hs)
  · intro hs
    exact ⟨f '' (f ⁻¹' s), ⟨_, hs, rfl⟩, image_preimage_subset f s⟩

/-- The coinduced group topology is the topology of the image filter basis. -/
theorem coinduced_eq (f : X →* G) :
    (GroupTopology.coinduced f).toTopologicalSpace = (imageBasis f).topology := by
  apply le_antisymm
  · let b : GroupTopology G :=
      { toTopologicalSpace := (imageBasis f).topology
        toIsTopologicalGroup := (imageBasis f).isTopologicalGroup }
    have hb : GroupTopology.coinduced f ≤ b := by
      refine sInf_le ?_
      change TopologicalSpace.coinduced f _ ≤ (imageBasis f).topology
      rw [← continuous_iff_coinduced_le]
      let _ := (imageBasis f).topology
      have _ := (imageBasis f).isTopologicalGroup
      apply continuous_of_continuousAt_one f
      rw [ContinuousAt, map_one, (imageBasis f).nhds_one_eq, imageBasis_filter]
      exact tendsto_map
    exact hb
  · rw [le_iff_nhds]
    intro x
    have h1 := @map_mul_left_nhds_one G (imageBasis f).topology _
      (imageBasis f).isTopologicalGroup x
    have h2 := @map_mul_left_nhds_one G (GroupTopology.coinduced f).toTopologicalSpace _
      (GroupTopology.coinduced f).toIsTopologicalGroup x
    rw [← h1, ← h2]
    apply map_mono
    rw [(imageBasis f).nhds_one_eq, imageBasis_filter]
    have hc := @Continuous.tendsto X G _ (GroupTopology.coinduced (f : X → G)).toTopologicalSpace
      _ (GroupTopology.coinduced_continuous (f : X → G)) 1
    rwa [map_one] at hc

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- The coinduced group topology has neighbourhood filter at `1` given by the
pushforward along `f` of the neighbourhood filter at `1` in `X`. -/
theorem nhds_one_eq (f : X →* G)
    (h : ‹TopologicalSpace G› = (GroupTopology.coinduced f).toTopologicalSpace) :
    𝓝 (1 : G) = map f (𝓝 1) := by
  rw [h, coinduced_eq, (imageBasis f).nhds_one_eq, imageBasis_filter]

/-- A homomorphism into its coinduced group topology is an open map. -/
theorem isOpenMap (f : X →* G)
    (h : ‹TopologicalSpace G› = (GroupTopology.coinduced f).toTopologicalSpace) :
    IsOpenMap f :=
  IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr (nhds_one_eq f h).le

/-- Local compactness passes to the coinduced group topology. -/
theorem locallyCompactSpace [LocallyCompactSpace X] (f : X →* G)
    (h : ‹TopologicalSpace G› = (GroupTopology.coinduced f).toTopologicalSpace) :
    LocallyCompactSpace G := by
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : X)
  refine (hKc.image (continuous_map (f : X → G) h)).locallyCompactSpace_of_mem_nhds_of_group
    (x := 1) ?_
  rw [nhds_one_eq f h]
  exact image_mem_map hK

omit [IsTopologicalGroup G] in
/-- The coinduced group topology is Hausdorff exactly when the kernel is closed. -/
theorem t2Space_iff (f : X →* G)
    (h : ‹TopologicalSpace G› = (GroupTopology.coinduced f).toTopologicalSpace) :
    T2Space G ↔ IsClosed (f.ker : Set X) := by
  constructor
  · intro _
    exact isClosed_singleton.preimage (continuous_map (f : X → G) h)
  · intro hk
    have hG : (imageBasis f).topology = ‹TopologicalSpace G› :=
      (coinduced_eq f).symm.trans h.symm
    rw [(imageBasis f).t2Space_iff_sInter_subset hG]
    intro y hy
    have hy' : ∀ U ∈ 𝓝 (1 : X), y ∈ f '' U := fun U hU => hy _ ⟨U, hU, rfl⟩
    obtain ⟨x, -, rfl⟩ := hy' univ univ_mem
    have hx : x ∈ closure (f.ker : Set X) := by
      rw [mem_closure_iff_nhds]
      intro t ht
      have hU : (fun u => x * u⁻¹) ⁻¹' t ∈ 𝓝 (1 : X) := by
        apply (continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds
        simpa using ht
      obtain ⟨u, hu, hfu⟩ := hy' _ hU
      refine ⟨x * u⁻¹, hu, ?_⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hfu, mul_inv_cancel]
    rw [hk.closure_eq, SetLike.mem_coe, MonoidHom.mem_ker] at hx
    exact hx

end CoinducedGroupTopology

end Langlands.Stabilization.TwistedElliptic
