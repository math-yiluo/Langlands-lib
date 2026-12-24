import Langlands.Topology.CellularSheaf.Sections
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Subdivision of locally finite cell decompositions -/

noncomputable section

open Set CategoryTheory

universe u v w r t a b

namespace Langlands.Topology.CellularSheaf

/-- Open cells in a space, with their face order. The space can be the support itself
or a larger ambient space. Each closed cell is covered by the partition. -/
structure Cells (X : Type a) [TopologicalSpace X] (P : Type u) [PartialOrder P] where
  region : P → Set X
  connected : ∀ p, IsConnected (region p)
  finiteNear : LocallyFinite region
  compactClosure : ∀ p, IsCompact (closure (region p))
  unique : ∀ {p q x}, x ∈ region p → x ∈ region q → p = q
  frontier : ∀ {p q x}, x ∈ region p → (x ∈ closure (region q) ↔ p ≤ q)
  covered : ∀ {p x}, x ∈ closure (region p) → ∃ q, x ∈ region q

variable {X : Type a} [TopologicalSpace X] {Y : Type b} [TopologicalSpace Y]
variable {P : Type u} {Q : Type v} {R : Type w} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
variable {k : Type r} [Field k] {F : Sheaf k P}

namespace Cells

/-- The points at which the section has nonzero value. -/
def support (K : Cells X P) (s : Sections F) : Set X := ⋃ p ∈ supp s, K.region p

theorem support_eq (K : Cells X P) (s : Sections F) :
    K.support s = ⋃ p ∈ supp s, closure (K.region p) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨p, hp, subset_closure h⟩
  · intro x hx
    obtain ⟨p, hp, h⟩ := mem_iUnion₂.mp hx
    obtain ⟨q, hq⟩ := K.covered h
    refine mem_iUnion₂.mpr ⟨q, ?_, hq⟩
    intro hz
    apply hp
    rw [← compatible s ((K.frontier hq).mp h), hz, map_zero]

theorem isClosed_support (K : Cells X P) (s : Sections F) : IsClosed (K.support s) := by
  rw [support_eq, ← iUnion_subtype (fun p => p ∈ supp s) (fun p => closure (K.region p.val))]
  exact (K.finiteNear.closure.comp_injective Subtype.val_injective).isClosed_iUnion
    (fun _ => isClosed_closure)

theorem compact_iff (K : Cells X P) (s : Sections F) :
    s ∈ compact F ↔ IsCompact (K.support s) := by
  constructor
  · intro h
    rw [support_eq]
    exact Set.Finite.isCompact_biUnion h (fun i _ => K.compactClosure i)
  · intro h
    refine (K.finiteNear.finite_nonempty_inter_compact h).subset ?_
    intro p hp
    obtain ⟨x, hx⟩ := (K.connected p).nonempty
    exact ⟨x, hx, mem_iUnion₂.mpr ⟨p, hp, hx⟩⟩

/-- A subdivision covers each old open face and places each new open cell in
one old open face. The carrier is determined by the regions. -/
structure Refines (L : Cells X Q) (K : Cells X P) : Prop where
  cover : ∀ {p z}, z ∈ K.region p → ∃ x, z ∈ L.region x
  inside : ∀ x, ∃ p, L.region x ⊆ K.region p

namespace Refines

variable {K : Cells X P} {L : Cells X Q} {M : Cells X R}

/-- The order map from a subdivision to the coarser cells. -/
def carrier (h : L.Refines K) : Q →o P where
  toFun x := (h.inside x).choose
  monotone' := by
    intro x y hxy
    obtain ⟨z, hz⟩ := (L.connected x).nonempty
    exact (K.frontier ((h.inside x).choose_spec hz)).mp
      (closure_mono (h.inside y).choose_spec ((L.frontier hz).mpr hxy))

theorem subset (h : L.Refines K) (x : Q) : L.region x ⊆ K.region (h.carrier x) :=
  (h.inside x).choose_spec

theorem eq_of_mem (h : L.Refines K) {x p z} (hx : z ∈ L.region x) (hp : z ∈ K.region p) :
    h.carrier x = p := K.unique (h.subset x hx) hp

theorem fibre_cover (h : L.Refines K) (p : P) :
    K.region p = ⋃ x ∈ h.carrier ⁻¹' {p}, L.region x := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨x, hx⟩ := h.cover hz
    exact mem_iUnion₂.mpr ⟨x, h.eq_of_mem hx hz, hx⟩
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    change h.carrier x = p at hx
    exact hx ▸ h.subset x hzx

theorem fibre_finite (h : L.Refines K) (p : P) : (h.carrier ⁻¹' {p}).Finite := by
  refine (L.finiteNear.finite_nonempty_inter_compact (K.compactClosure p)).subset ?_
  intro x hx
  obtain ⟨z, hz⟩ := (L.connected x).nonempty
  change h.carrier x = p at hx
  exact ⟨z, hz, subset_closure (hx ▸ h.subset x hz)⟩

theorem lift (h : L.Refines K) (x : Q) (p : P) (hp : h.carrier x ≤ p) :
    ∃ y, x ≤ y ∧ h.carrier y = p := by
  obtain ⟨z, hz⟩ := (L.connected x).nonempty
  have hc : z ∈ closure (K.region p) := (K.frontier (h.subset x hz)).mpr hp
  rw [h.fibre_cover p, (h.fibre_finite p).closure_biUnion] at hc
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hc
  exact ⟨y, (L.frontier hz).mp hzy, hy⟩

/-- On an old open face, the two colours of a comparison-invariant predicate
would give a separation by finite unions of closed cells. -/
theorem constant (h : L.Refines K) (p : P) (A : Q → Prop)
    (step : ∀ x y, h.carrier x = p → h.carrier y = p → x ≤ y → (A x ↔ A y))
    (x y : Q) (hx : h.carrier x = p) (hy : h.carrier y = p) (ax : A x) : A y := by
  classical
  by_contra ny
  let U (B : Q → Prop) := ⋃ i ∈ {i | h.carrier i = p ∧ B i}, closure (L.region i)
  have closed (B : Q → Prop) : IsClosed (U B) := by
    have fin : {i | h.carrier i = p ∧ B i}.Finite :=
      (h.fibre_finite p).subset fun i hi => hi.1
    exact fin.isClosed_biUnion fun _ _ => isClosed_closure
  have hit (B : Q → Prop) (i : Q) (hi : h.carrier i = p) (bi : B i) :
      (K.region p ∩ U B).Nonempty := by
    obtain ⟨z, hz⟩ := (L.connected i).nonempty
    exact ⟨z, hi ▸ h.subset i hz, mem_iUnion₂.mpr ⟨i, ⟨hi, bi⟩, subset_closure hz⟩⟩
  have cover : K.region p ⊆ U A ∪ U (fun i => ¬ A i) := by
    intro z hz
    obtain ⟨i, hi⟩ := h.cover hz
    by_cases ai : A i
    · exact .inl (mem_iUnion₂.mpr ⟨i, ⟨h.eq_of_mem hi hz, ai⟩, subset_closure hi⟩)
    · exact .inr (mem_iUnion₂.mpr ⟨i, ⟨h.eq_of_mem hi hz, ai⟩, subset_closure hi⟩)
  obtain ⟨z, hz, hu, hv⟩ := isPreconnected_closed_iff.mp (K.connected p).isPreconnected
    _ _ (closed A) (closed (fun i => ¬ A i)) cover (hit A x hx ax) (hit _ y hy ny)
  obtain ⟨i, hi⟩ := h.cover hz
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hu
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp hv
  have ci := h.eq_of_mem hi hz
  have ai := (step i j ci hj.1 ((L.frontier hi).mp hzj)).mpr hj.2
  exact hl.2 ((step i l ci hl.1 ((L.frontier hi).mp hzl)).mp ai)

theorem isCarrier (h : L.Refines K) : IsCarrier h.carrier where
  surj p := by
    obtain ⟨z, hz⟩ := (K.connected p).nonempty
    obtain ⟨x, hx⟩ := h.cover hz
    exact ⟨x, h.eq_of_mem hx hz⟩
  finite := h.fibre_finite
  lift := h.lift
  connected p A step x y hx hy :=
    ⟨h.constant p A step x y hx hy, h.constant p A step y x hy hx⟩

theorem trans (g : M.Refines L) (h : L.Refines K) : M.Refines K where
  cover hz := by
    obtain ⟨_, hx⟩ := h.cover hz
    exact g.cover hx
  inside x := ⟨_, (g.subset x).trans (h.subset _)⟩

theorem carrier_trans (g : M.Refines L) (h : L.Refines K) :
    (g.trans h).carrier = h.carrier.comp g.carrier := by
  ext x
  obtain ⟨z, hz⟩ := (M.connected x).nonempty
  exact (g.trans h).eq_of_mem hz (h.subset _ (g.subset _ hz))

/-- Subdivision preserves even the underlying subset of nonvanishing points. -/
theorem support_pull (h : L.Refines K) (s : Sections F) :
    L.support (h.isCarrier.sectionsEquiv F s) = K.support s := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨h.carrier x, hx, h.subset x hzx⟩
  · intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz
    obtain ⟨x, hx⟩ := h.cover hzp
    refine mem_iUnion₂.mpr ⟨x, ?_, hx⟩
    change h.carrier x ∈ supp s
    rw [h.eq_of_mem hx hzp]
    exact hp

/-- Pullback of geometrically compact sections. -/
def compactEquiv (h : L.Refines K) (F : Sheaf k P) :
    compact F ≃ₗ[k] compact (pull h.carrier F) := h.isCarrier.compactEquiv F

end Refines

/-- A cellular homeomorphism, specified on the ambient spaces and open cells. -/
structure Iso (K : Cells X P) (K' : Cells Y Q) where
  space : X ≃ₜ Y
  faces : P ≃ Q
  image : ∀ p, space '' K.region p = K'.region (faces p)

namespace Iso

variable {K : Cells X P} {K' : Cells Y Q}

/-- Incidences are recovered from points and closures. -/
def orderIso (e : K.Iso K') : P ≃o Q where
  toEquiv := e.faces
  map_rel_iff' := by
    intro p q
    obtain ⟨z, hz⟩ := (K.connected p).nonempty
    have hz' : e.space z ∈ K'.region (e.faces p) := e.image p ▸ mem_image_of_mem _ hz
    change e.faces p ≤ e.faces q ↔ p ≤ q
    rw [← K'.frontier hz', ← K.frontier hz, ← e.image, ← e.space.image_closure]
    exact e.space.injective.mem_set_image

def index (e : K.Iso K') : P →o Q := e.orderIso

theorem isCarrier (e : K.Iso K') : IsCarrier e.index := IsCarrier.orderIso e.orderIso

theorem mem (e : K.Iso K') {p : P} {z : X} (hz : z ∈ K.region p) :
    e.space z ∈ K'.region (e.index p) := by
  change e.space z ∈ K'.region (e.faces p)
  rw [← e.image]
  exact mem_image_of_mem _ hz

variable {S : Type*} [PartialOrder S] {L : Cells X R} {L' : Cells Y S}

/-- Subdivision commutes with reindexing by the same cellular homeomorphism
on the two levels. -/
theorem square (e : K.Iso K') (f : L.Iso L') (same : e.space = f.space)
    (h : L.Refines K) (g : L'.Refines K') :
    e.index.comp h.carrier = g.carrier.comp f.index := by
  apply DFunLike.ext
  intro x
  obtain ⟨z, hz⟩ := (L.connected x).nonempty
  have he := e.mem (h.subset x hz)
  rw [same] at he
  exact (g.eq_of_mem (f.mem hz) he).symm

end Iso

end Cells

namespace IsCarrier

variable {c d : Q →o P}

/-- Reindexing along equal maps, transporting sections by the induced sheaf identity. -/
theorem sections_congr (hc : IsCarrier c) (hd : IsCarrier d) (e : c = d) (s : Sections F) :
    mapSections (eqToHom (congrArg (fun a => pull a F) e)) (hc.sectionsEquiv F s) =
      hd.sectionsEquiv F s := by
  subst d
  rfl

theorem compact_congr (hc : IsCarrier c) (hd : IsCarrier d) (e : c = d) (s : compact F) :
    mapCompact (eqToHom (congrArg (fun a => pull a F) e)) (hc.compactEquiv F s) =
      hd.compactEquiv F s := by
  subst d
  rfl

theorem hom_congr (hc : IsCarrier c) (hd : IsCarrier d) (e : c = d)
    {F G : P ⥤ ModuleCat.{t} k} (α : F ⟶ G) :
    hc.homEquiv F G α ≫ eqToHom (congrArg (fun a => pull a G) e) =
      eqToHom (congrArg (fun a => pull a F) e) ≫ hd.homEquiv F G α := by
  subst d
  simp

end IsCarrier

namespace Cells.Iso

variable {S : Type*} [PartialOrder S] {K : Cells X P} {K' : Cells Y Q}
  {L : Cells X R} {L' : Cells Y S} (e : K.Iso K') (f : L.Iso L') (same : e.space = f.space)
  (h : L.Refines K) (g : L'.Refines K') {F : Sheaf k Q}

theorem sections_square (s : Sections F) :
    mapSections (eqToHom (congrArg (fun a => pull a F) (e.square f same h g)))
      (h.isCarrier.sectionsEquiv _ (e.isCarrier.sectionsEquiv F s)) =
      f.isCarrier.sectionsEquiv _ (g.isCarrier.sectionsEquiv F s) :=
  (e.isCarrier.comp h.isCarrier).sections_congr (g.isCarrier.comp f.isCarrier)
    (e.square f same h g) s

theorem compact_square (s : compact F) :
    mapCompact (eqToHom (congrArg (fun a => pull a F) (e.square f same h g)))
      (h.isCarrier.compactEquiv _ (e.isCarrier.compactEquiv F s)) =
      f.isCarrier.compactEquiv _ (g.isCarrier.compactEquiv F s) :=
  (e.isCarrier.comp h.isCarrier).compact_congr (g.isCarrier.comp f.isCarrier)
    (e.square f same h g) s

theorem hom_square {F G : Q ⥤ ModuleCat.{t} k} (α : F ⟶ G) :
    h.isCarrier.homEquiv _ _ (e.isCarrier.homEquiv F G α) ≫
      eqToHom (congrArg (fun a => pull a G) (e.square f same h g)) =
    eqToHom (congrArg (fun a => pull a F) (e.square f same h g)) ≫
      f.isCarrier.homEquiv _ _ (g.isCarrier.homEquiv F G α) :=
  (e.isCarrier.comp h.isCarrier).hom_congr (g.isCarrier.comp f.isCarrier)
    (e.square f same h g) α

end Cells.Iso

end Langlands.Topology.CellularSheaf
