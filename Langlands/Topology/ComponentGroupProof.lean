import Langlands.Topology.ComponentGroup

/-! # Component exactness by means of clopen subgroups -/

universe u v

namespace Langlands.Topology

open _root_.Topology

variable (G : Type u) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The component projection is the quotient map on underlying sets. -/
theorem componentProjection_surjective : Function.Surjective (componentProjection G) :=
  Con.mk'_surjective

/-- The kernel of the component projection consists of the elements in the identity component. -/
theorem componentProjection_ker :
    ((componentProjection G).ker : Set G) = connectedComponent (1 : G) := by
  ext x
  exact ConnectedComponents.coe_eq_coe'

variable {G} {H : Type v} [Group H] [TopologicalSpace H] [SeparatelyContinuousMul H]

@[simp] theorem componentMap_projection (f : G →* H) (hf : Continuous f) (x : G) :
    componentMap f hf (componentProjection G x) = componentProjection H (f x) := rfl

private theorem exact_of_quotient (f : G →* H) (hf : IsQuotientMap f)
    (ho : IsOpen (connectedComponent (1 : G))) :
    Function.MulExact ((componentProjection G).comp f.ker.subtype)
      (componentMap f hf.continuous) := by
  let U := (componentProjection G).ker.map f
  have hu : IsOpen (U : Set H) := by
    apply hf.isCoinducing.isOpen_preimage.mp
    exact Subgroup.isOpen_mono (Subgroup.le_comap_map f (componentProjection G).ker)
      ((componentProjection_ker G).symm ▸ ho)
  have hc : IsClopen (U : Set H) := ⟨U.isClosed_of_isOpen hu, hu⟩
  intro c
  obtain ⟨x, rfl⟩ := componentProjection_surjective G c
  constructor
  · intro hx
    have hm : f x ∈ connectedComponent (1 : H) := by
      rw [← componentProjection_ker]
      exact hx
    obtain ⟨y, hy, he⟩ := hc.connectedComponent_subset U.one_mem hm
    refine ⟨⟨x * y⁻¹, ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    · change componentProjection G (x * y⁻¹) = _
      rw [map_mul, map_inv, show componentProjection G y = 1 from hy, inv_one, mul_one]
  · rintro ⟨y, hy⟩
    rw [← hy]
    change componentProjection H (f y.val) = 1
    rw [show f y.val = 1 from y.property, map_one]

private theorem equiv_of_open_kernel {B : Type v} [Group B] (g : G →* B)
    (hs : Function.Surjective g) (ho : IsOpen (g.ker : Set G)) (hc : IsPreconnected (g.ker : Set G)) :
    ∃! e : ComponentGroup G ≃* B, ∀ x, e (componentProjection G x) = g x := by
  have hcl : IsClopen (g.ker : Set G) := ⟨g.ker.isClosed_of_isOpen ho, ho⟩
  have hker : (componentProjection G).ker = g.ker := by
    apply SetLike.coe_injective
    rw [componentProjection_ker]
    exact Set.Subset.antisymm (hcl.connectedComponent_subset g.ker.one_mem)
      (hc.subset_connectedComponent g.ker.one_mem)
  let e := QuotientGroup.quotientKerEquivOfSurjective _ (componentProjection_surjective G)
  let d := QuotientGroup.liftEquiv (componentProjection G).ker hs hker
  have he (x : G) : (e.symm.trans d) (componentProjection G x) = g x := by
    have h : e.symm (componentProjection G x) = (x : G ⧸ (componentProjection G).ker) :=
      (MulEquiv.symm_apply_eq _).mpr rfl
    rw [MulEquiv.trans_apply, h]
    rfl
  refine ⟨_, he, ?_⟩
  intro e' he'
  apply MulEquiv.ext
  intro c
  obtain ⟨x, rfl⟩ := componentProjection_surjective G c
  exact (he' x).trans (he x).symm

/-- Surjectivity, kernel, exactness for quotient maps, and the unique comparison
with a quotient by an open preconnected subgroup. -/
theorem componentGroup_spec : ComponentGroupStatement.{u,v} := by
  intro G _ _ _
  refine ⟨componentProjection_surjective G, componentProjection_ker G, ?_,
    fun _ _ g => equiv_of_open_kernel g⟩
  intro H _ _ _ f hf ho
  refine ⟨?_, exact_of_quotient f hf ho⟩
  intro c
  obtain ⟨y, rfl⟩ := componentProjection_surjective H c
  obtain ⟨x, rfl⟩ := hf.surjective y
  exact ⟨componentProjection G x, rfl⟩

end Langlands.Topology
