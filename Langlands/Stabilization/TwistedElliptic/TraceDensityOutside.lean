import Langlands.Stabilization.TwistedElliptic.TraceDensityPlacewise
import Langlands.Stabilization.TwistedElliptic.InnerTransportReductionProof

/-! # Restricting comparisons away from a finite set of places -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {F : Type u} [Field F] [NumberField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}
  {s t : Finset (Place F)} {p : Place F}

theorem outside_anti (hst : s ⊆ t) : outside S t ≤ outside S s := by
  intro x hx
  obtain ⟨h, he⟩ := (mem_outside S t x).mp hx
  exact (mem_outside S s x).mpr ⟨h, fun q hq => he q (hst hq)⟩

theorem atOnly_le_outside (hp : p ∉ s) : atOnly S p ≤ outside S s := by
  intro x hx
  obtain ⟨h, he⟩ := (mem_atOnly S p x).mp hx
  exact (mem_outside S s x).mpr ⟨h, fun q hq => he q (fun e => hp (e ▸ hq))⟩

/-- A comparison on outside subgroups which preserves and reflects
triviality at every place. -/
structure OutsideEquiv (S : Subgroup (AdelicGroupPoints F H))
    (T : Subgroup (AdelicGroupPoints F J)) (s : Finset (Place F)) where
  equiv : outside S s ≃ₜ* outside T s
  support : ∀ (x : outside S s) (p : Place F),
    atPlace F J p (equiv x).val = 1 ↔ atPlace F H p x.val = 1

namespace OutsideEquiv

variable (e : OutsideEquiv S T s)

def symm : OutsideEquiv T S s where
  equiv := e.equiv.symm
  support y p := by
    have h := e.support (e.equiv.symm y) p
    rw [e.equiv.apply_symm_apply] at h
    exact h.symm

private def narrow {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    {A U : Subgroup X} {B V : Subgroup Y} (f : U ≃ₜ* V)
    (ha : A ≤ U) (hb : B ≤ V)
    (h : ∀ x : U, (f x).val ∈ B ↔ x.val ∈ A) : A ≃ₜ* B where
  toFun x := ⟨_, (h (Subgroup.inclusion ha x)).mpr x.property⟩
  invFun y := ⟨_, (h (f.symm (Subgroup.inclusion hb y))).mp (by
    rw [f.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (congrArg (fun z : U => z.val)
    (f.symm_apply_apply (Subgroup.inclusion ha x)))
  right_inv y := Subtype.ext (congrArg (fun z : V => z.val)
    (f.apply_symm_apply (Subgroup.inclusion hb y)))
  map_mul' x y := Subtype.ext (congrArg (fun z : V => z.val)
    (map_mul f (Subgroup.inclusion ha x) (Subgroup.inclusion ha y)))
  continuous_toFun := by
    have h' : Continuous (Subgroup.inclusion ha) := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (f.continuous.comp h')).subtype_mk _
  continuous_invFun := by
    have h' : Continuous (Subgroup.inclusion hb) := continuous_subtype_val.subtype_mk _
    exact (continuous_subtype_val.comp (f.symm.continuous.comp h')).subtype_mk _

private theorem narrow_val {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    {A U : Subgroup X} {B V : Subgroup Y} (f : U ≃ₜ* V)
    (ha : A ≤ U) (hb : B ≤ V)
    (h : ∀ x : U, (f x).val ∈ B ↔ x.val ∈ A) (x : A) :
    (narrow f ha hb h x).val = (f (Subgroup.inclusion ha x)).val := rfl

private theorem narrow_trans {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    {A U R : Subgroup X} {B V W : Subgroup Y} (f : U ≃ₜ* V)
    (ha : A ≤ U) (hb : B ≤ V)
    (h : ∀ x : U, (f x).val ∈ B ↔ x.val ∈ A)
    (hr : R ≤ A) (hw : W ≤ B)
    (h' : ∀ x : A, (narrow f ha hb h x).val ∈ W ↔ x.val ∈ R)
    (h'' : ∀ x : U, (f x).val ∈ W ↔ x.val ∈ R) :
    narrow (narrow f ha hb h) hr hw h' = narrow f (hr.trans ha) (hw.trans hb) h'' := rfl

private theorem narrow_symm_val {X Y : Type*} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    {A U : Subgroup X} {B V : Subgroup Y} (f : U ≃ₜ* V)
    (ha : A ≤ U) (hb : B ≤ V)
    (h : ∀ x : U, (f x).val ∈ B ↔ x.val ∈ A) (y : B) :
    ((narrow f ha hb h).symm y).val = (f.symm (Subgroup.inclusion hb y)).val := rfl

private theorem restrict_mem (t : Finset (Place F)) (x : outside S s) :
    (e.equiv x).val ∈ outside T t ↔ x.val ∈ outside S t := by
  rw [mem_outside, mem_outside]
  simp only [e.support, ((mem_outside _ _ _).mp x.property).1,
    ((mem_outside _ _ _).mp (e.equiv x).property).1]

/-- Restriction to the groups trivial on the larger finite set. -/
def restrict (hst : s ⊆ t) : OutsideEquiv S T t where
  equiv := narrow e.equiv (outside_anti hst) (outside_anti hst) (e.restrict_mem t)
  support x p := by
    rw [narrow_val]
    simpa only [Subgroup.coe_inclusion] using e.support (Subgroup.inclusion (outside_anti hst) x) p

theorem restrict_val (hst : s ⊆ t) (x : outside S t) :
    ((e.restrict hst).equiv x).val = (e.equiv (Subgroup.inclusion (outside_anti hst) x)).val :=
  narrow_val e.equiv (outside_anti hst) (outside_anti hst) (e.restrict_mem t) x

private theorem single_mem (p : Place F) (x : outside S s) :
    (e.equiv x).val ∈ atOnly T p ↔ x.val ∈ atOnly S p := by
  rw [mem_atOnly, mem_atOnly]
  simp only [e.support, ((mem_outside _ _ _).mp x.property).1,
    ((mem_outside _ _ _).mp (e.equiv x).property).1]

/-- Restriction to a single factor off the exceptional set. -/
def single (hp : p ∉ s) : atOnly S p ≃ₜ* atOnly T p :=
  narrow e.equiv (atOnly_le_outside hp) (atOnly_le_outside hp) (e.single_mem p)

theorem single_val (hp : p ∉ s) (x : atOnly S p) :
    (e.single hp x).val = (e.equiv (Subgroup.inclusion (atOnly_le_outside hp) x)).val :=
  narrow_val e.equiv (atOnly_le_outside hp) (atOnly_le_outside hp) (e.single_mem p) x

theorem restrict_trans {u : Finset (Place F)} (hst : s ⊆ t) (htu : t ⊆ u) :
    ((e.restrict hst).restrict htu).equiv = (e.restrict (hst.trans htu)).equiv :=
  narrow_trans e.equiv (outside_anti hst) (outside_anti hst) (e.restrict_mem t)
    (outside_anti htu) (outside_anti htu) ((e.restrict hst).restrict_mem u) (e.restrict_mem u)

theorem restrict_single (hst : s ⊆ t) (hp : p ∉ t) :
    (e.restrict hst).single hp = e.single (fun h => hp (hst h)) :=
  narrow_trans e.equiv (outside_anti hst) (outside_anti hst) (e.restrict_mem t)
    (atOnly_le_outside hp) (atOnly_le_outside hp) ((e.restrict hst).single_mem p) (e.single_mem p)

theorem restrict_symm_val (hst : s ⊆ t) (y : outside T t) :
    ((e.restrict hst).equiv.symm y).val = (e.symm.equiv (Subgroup.inclusion (outside_anti hst) y)).val :=
  narrow_symm_val e.equiv (outside_anti hst) (outside_anti hst) (e.restrict_mem t) y

variable [IsAffine H.X.left] [IsAffine J.X.left]

omit [IsAffine J.X.left] in
private theorem small_image (hS : IsClosed (S : Set (AdelicGroupPoints F H)))
    {C : Set (AdelicGroupPoints F H)} (hc : IsCompact C)
    {D : Set (AdelicGroupPoints F J)} (hD : D ∈ 𝓝 1) :
    ∃ t : Finset (Place F), ∀ x : outside S s, x.val ∈ C →
      (∀ p ∈ t, atPlace F H p x.val = 1) → (e.equiv x).val ∈ D := by
  let K := (Subtype.val : outside S s → _) ⁻¹' C
  let W := (fun x => (e.equiv x).val) ⁻¹' interior D
  have hK : IsCompact K :=
    (isClosed_outside hS s).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hW : IsOpen W := isOpen_interior.preimage (continuous_subtype_val.comp e.equiv.continuous)
  have h1 : (1 : outside S s) ∈ W := by
    change (e.equiv 1).val ∈ interior D
    rw [map_one]
    exact mem_interior_iff_mem_nhds.mpr hD
  let U (p : Place F) := {x : outside S s | atPlace F H p x.val ≠ 1}
  have ho (p : Place F) : IsOpen (U p) :=
    isClosed_singleton.isOpen_compl.preimage ((atPlace F H p).continuous.comp continuous_subtype_val)
  have hcov : K \ W ⊆ ⋃ p, U p := by
    intro x hx
    by_contra h
    apply hx.2
    have he : x = 1 := by
      apply Subtype.ext
      apply ext_atPlace F H
      intro p
      rw [Subgroup.coe_one, map_one]
      exact Classical.byContradiction fun hn => h (Set.mem_iUnion.mpr ⟨p, hn⟩)
    exact he.symm ▸ h1
  obtain ⟨t, ht⟩ := (hK.diff hW).elim_finite_subcover U ho hcov
  refine ⟨t, fun x hx hxt => interior_subset ?_⟩
  change x ∈ W
  by_contra hn
  obtain ⟨p, hp, hne⟩ := Set.mem_iUnion₂.mp (ht ⟨hx, hn⟩)
  exact hne (hxt p hp)

/-- A fixed compact neighborhood on either side cuts out corresponding
sets when restricted to sufficiently many place kernels. -/
theorem eventually_image (hS : IsClosed (S : Set (AdelicGroupPoints F H)))
    (hT : IsClosed (T : Set (AdelicGroupPoints F J)))
    {C : Set (AdelicGroupPoints F H)} (hc : IsCompact C) (hC : C ∈ 𝓝 1)
    {D : Set (AdelicGroupPoints F J)} (hd : IsCompact D) (hD : D ∈ 𝓝 1) :
    ∀ᶠ t : Finset (Place F) in atTop, ∀ hst : s ⊆ t,
      (e.restrict hst).equiv '' (Subtype.val ⁻¹' C) = Subtype.val ⁻¹' D := by
  obtain ⟨u, hu⟩ := e.small_image hS hc hD
  obtain ⟨v, hv⟩ := e.symm.small_image hT hd hC
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop v] with t hut hvt
  intro hst
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((e.restrict hst).equiv x).val ∈ D
    rw [restrict_val]
    apply hu
    · rw [Subgroup.coe_inclusion]
      exact hx
    · intro p hp
      rw [Subgroup.coe_inclusion]
      exact ((mem_outside _ _ _).mp x.property).2 p (hut hp)
  · intro hy
    refine ⟨(e.restrict hst).equiv.symm y, ?_, (e.restrict hst).equiv.apply_symm_apply _⟩
    change ((e.restrict hst).equiv.symm y).val ∈ C
    rw [restrict_symm_val]
    apply hv
    · rw [Subgroup.coe_inclusion]
      exact hy
    · intro p hp
      rw [Subgroup.coe_inclusion]
      exact ((mem_outside _ _ _).mp y.property).2 p (hvt hp)

end OutsideEquiv
end Langlands.Stabilization.TwistedElliptic.TraceDensity
