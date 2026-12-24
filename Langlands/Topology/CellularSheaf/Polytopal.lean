import Langlands.Topology.CellularSheaf.Subdivision
import Langlands.Topology.Polyhedral.Basic
import Mathlib.Analysis.Convex.PathConnected

/-! # Cellular sheaf comparisons for polytopal subdivisions -/

noncomputable section

open Set

namespace Langlands.Topology.CellularSheaf

open Polyhedral

universe a b u v r

section Finite

variable {V : Type a} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type b} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The relatively open cells of the finite complex, with its actual face order. -/
def polyhedralCells (K : Polyhedral.Complex V) : Cells V K.Face where
  region := Polyhedral.Complex.Face.region
  connected F := F.region_convex.isConnected F.region_nonempty
  finiteNear := locallyFinite_of_finite _
  compactClosure F := by
    rw [F.closure_region_eq]
    exact F.compact
  unique := Polyhedral.Complex.Face.eq_of_mem
  frontier := by
    intro F G z hz
    rw [G.closure_region_eq]
    exact ⟨Polyhedral.Complex.Face.le_of_mem hz, fun h => h (F.region_subset hz)⟩
  covered := by
    intro F z hz
    rw [F.closure_region_eq] at hz
    exact Polyhedral.Complex.mem_support.mp (F.subset_support hz)

variable {K L : Polyhedral.Complex V} {K' L' : Polyhedral.Complex W}

theorem polyhedralRefines (h : Polyhedral.Refines L K) :
    (polyhedralCells L).Refines (polyhedralCells K) where
  inside := h.contains
  cover := by
    intro F z hz
    apply Polyhedral.Complex.mem_support.mp
    rw [h.support_eq]
    exact F.subset_support (F.region_subset hz)

theorem polyhedral_carrier (h : Polyhedral.Refines L K) :
    (polyhedralRefines h).carrier = h.carrier := by
  apply DFunLike.ext
  intro C
  exact (h.carrier_eq.mpr ((polyhedralRefines h).subset C)).symm

/-- Descent along the library's polytopal carrier with no extra hypotheses. -/
theorem polyhedral_isCarrier (h : Polyhedral.Refines L K) : IsCarrier h.carrier := by
  rw [← polyhedral_carrier h]
  exact (polyhedralRefines h).isCarrier

/-- A bijection on closed cells induced by a real affine equivalence also
identifies their relative interiors. -/
def affineIso (e : V ≃ᵃ[ℝ] W) (a : K.Face ≃ K'.Face)
    (ha : ∀ F : K.Face, e '' F.val = (a F).val) : (polyhedralCells K).Iso (polyhedralCells K') where
  space := e.toContinuousAffineEquiv.toHomeomorph
  faces := a
  image F := by
    change e '' intrinsicInterior ℝ F.val = intrinsicInterior ℝ (a F).val
    rw [← e.intrinsicInterior_image, ha]

theorem affine_carrier (h : Polyhedral.Refines L K) (h' : Polyhedral.Refines L' K')
    (e : V ≃ᵃ[ℝ] W) (a : K.Face ≃ K'.Face) (b : L.Face ≃ L'.Face)
    (ha : ∀ F : K.Face, e '' F.val = (a F).val)
    (hb : ∀ C : L.Face, e '' C.val = (b C).val) (C : L.Face) :
    a (h.carrier C) = h'.carrier (b C) := by
  have he := (affineIso e a ha).square (affineIso e b hb) rfl
    (polyhedralRefines h) (polyhedralRefines h')
  rw [polyhedral_carrier h, polyhedral_carrier h'] at he
  exact DFunLike.congr_fun he C

end Finite

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- A finite polytopal subdivision in coordinates on one closed old face.
`U` indexes all new open cells in that closed face. -/
structure FaceChart (p : P) (U : Set Q) where
  V : Type a
  [norm : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  old : Polyhedral.Complex V
  fine : Polyhedral.Complex V
  subdiv : Polyhedral.Refines fine old
  coarseIndex : old.Face ≃o Set.Iic p
  fineIndex : fine.Face ≃o U

attribute [instance] FaceChart.norm FaceChart.space FaceChart.finite

namespace FaceChart

variable {p : P} {U : Set Q}

/-- Use the actual carrier in the chart, with both index changes. -/
def carrier (A : FaceChart p U) : U →o Set.Iic p :=
  (A.coarseIndex : A.old.Face →o Set.Iic p).comp
    (A.subdiv.carrier.comp (A.fineIndex.symm : U →o A.fine.Face))

theorem isCarrier (A : FaceChart p U) : IsCarrier A.carrier :=
  (IsCarrier.orderIso A.coarseIndex).comp
    ((polyhedral_isCarrier A.subdiv).comp (IsCarrier.orderIso A.fineIndex.symm))

end FaceChart

/-- Charts of a subdivision on an arbitrary face poset. Membership in a closed
old face is read off from any chart containing the new cell. -/
structure SubdivisionAtlas (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] where
  patch : P → Set Q
  lower : ∀ p, IsLowerSet (patch p)
  cover : ∀ x, ∃ p, x ∈ patch p
  chart : ∀ p, FaceChart.{a} p (patch p)
  compatible : ∀ p (x : patch p) q, x.val ∈ patch q ↔ ((chart p).carrier x).val ≤ q

namespace SubdivisionAtlas

variable (A : SubdivisionAtlas P Q)

private def index (x : Q) : P :=
  ((A.chart (A.cover x).choose).carrier ⟨x, (A.cover x).choose_spec⟩).val

private theorem mem_iff_index (x : Q) (p : P) : x ∈ A.patch p ↔ A.index x ≤ p :=
  A.compatible _ ⟨x, (A.cover x).choose_spec⟩ p

/-- The least old closed face containing a new cell. -/
def carrier : Q →o P where
  toFun := A.index
  monotone' := by
    intro x y h
    exact (A.mem_iff_index x _).mp (A.lower _ h ((A.mem_iff_index y _).mpr le_rfl))

theorem mem_patch (x : Q) (p : P) : x ∈ A.patch p ↔ A.carrier x ≤ p := A.mem_iff_index x p

theorem carrier_chart (p : P) (x : A.patch p) :
    A.carrier x.val = ((A.chart p).carrier x).val := by
  apply le_antisymm
  · exact (A.mem_patch _ _).mp ((A.compatible p x _).mpr le_rfl)
  · exact (A.compatible p x _).mp ((A.mem_patch _ _).mpr le_rfl)

theorem isCarrier : IsCarrier A.carrier where
  surj p := by
    obtain ⟨x, hx⟩ := (A.chart p).isCarrier.surj ⟨p, le_rfl⟩
    exact ⟨x.val, (A.carrier_chart p x).trans (congrArg Subtype.val hx)⟩
  finite p := by
    have fin : Finite (A.patch p) := Finite.of_surjective _ (A.chart p).fineIndex.surjective
    exact (Set.toFinite (A.patch p)).subset fun x (hx : A.carrier x = p) =>
      (A.mem_patch x p).mpr hx.le
  lift x p h := by
    let a : A.patch p := ⟨x, (A.mem_patch x p).mpr h⟩
    obtain ⟨y, hy, he⟩ := (A.chart p).isCarrier.lift a ⟨p, le_rfl⟩
      ((A.chart p).carrier a).property
    exact ⟨y.val, hy, (A.carrier_chart p y).trans (congrArg Subtype.val he)⟩
  connected p B step x y hx hy := by
    let a : A.patch p := ⟨x, (A.mem_patch x p).mpr hx.le⟩
    let b : A.patch p := ⟨y, (A.mem_patch y p).mpr hy.le⟩
    have top (z : A.patch p) : (A.chart p).carrier z = ⟨p, le_rfl⟩ ↔ A.carrier z.val = p := by
      rw [A.carrier_chart p z]
      exact Subtype.ext_iff
    exact (A.chart p).isCarrier.connected ⟨p, le_rfl⟩ (fun z => B z.val)
      (fun i j hi hj => step _ _ ((top i).mp hi) ((top j).mp hj)) a b
      ((top a).mpr hx) ((top b).mpr hy)

/-- The global compact section equivalence from the finite charts. -/
def compactEquiv {k : Type r} [Field k] (F : Sheaf k P) :
    compact F ≃ₗ[k] compact (pull A.carrier F) := A.isCarrier.compactEquiv F

/-- On a common realization the chart carrier is the one determined by
containment of open cells. -/
theorem carrier_eq {X : Type*} [TopologicalSpace X] {K : Cells X P} {L : Cells X Q}
    (h : L.Refines K) (hpatch : ∀ x p, x ∈ A.patch p ↔ L.region x ⊆ closure (K.region p)) :
    A.carrier = h.carrier := by
  apply DFunLike.ext
  intro x
  obtain ⟨z, hz⟩ := (L.connected x).nonempty
  refine le_antisymm ((A.mem_patch x _).mp ((hpatch x _).mpr
    ((h.subset x).trans subset_closure))) ?_
  exact (K.frontier (h.subset x hz)).mp ((hpatch x _).mp ((A.mem_patch x _).mpr le_rfl) hz)

theorem square {P' Q' : Type*} [PartialOrder P'] [PartialOrder Q']
    (B : SubdivisionAtlas P' Q') (e : P ≃o P') (f : Q ≃o Q')
    (hp : ∀ x p, f x ∈ B.patch (e p) ↔ x ∈ A.patch p) :
    (e : P →o P').comp A.carrier = B.carrier.comp (f : Q →o Q') := by
  apply DFunLike.ext
  intro x
  change e (A.carrier x) = B.carrier (f x)
  apply le_antisymm
  · apply e.le_symm_apply.mp
    exact (A.mem_patch _ _).mp ((hp _ _).mp ((B.mem_patch _ _).mpr
      (e.apply_symm_apply _).ge))
  · exact (B.mem_patch _ _).mp ((hp _ _).mpr ((A.mem_patch _ _).mpr le_rfl))

section Restriction

variable {V : Type a} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K L : Polyhedral.Complex V}

/-- The restriction to a set has the induced order on the cells contained there. -/
def restrictIso (K : Polyhedral.Complex V) (s : Set V) :
    (K.restrict s).Face ≃o {C : K.Face | C.val ⊆ s} where
  toFun C := ⟨K.inclusion s C, C.property.2⟩
  invFun C := ⟨C.val.val, C.val.property, C.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Restrict a genuine finite subdivision to each old closed face. -/
def ofRefines (h : Polyhedral.Refines L K) : SubdivisionAtlas.{a, a, a} K.Face L.Face where
  patch F := {C | C.val ⊆ F.val}
  lower _ := fun _ _ hle hs => Set.Subset.trans hle hs
  cover C := ⟨h.carrier C, h.carrier_le.mp le_rfl⟩
  chart F := {
    V := V
    old := K.restrict F.val
    fine := L.restrict F.val
    subdiv := h.restrict F
    coarseIndex := restrictIso K F.val
    fineIndex := restrictIso L F.val }
  compatible F C G := by
    let D := (restrictIso L F.val).symm C
    change C.val.val ⊆ G.val ↔ K.inclusion F.val ((h.restrict F).carrier D) ≤ G
    rw [← h.carrier_restrict F D]
    exact h.carrier_le.symm

theorem ofRefines_carrier (h : Polyhedral.Refines L K) : (ofRefines h).carrier = h.carrier := by
  apply DFunLike.ext
  intro C
  exact le_antisymm (((ofRefines h).mem_patch _ _).mp (h.carrier_le.mp le_rfl))
    (h.carrier_le.mpr (((ofRefines h).mem_patch _ _).mpr le_rfl))

end Restriction

end SubdivisionAtlas

end Langlands.Topology.CellularSheaf
