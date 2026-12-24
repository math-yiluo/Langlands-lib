import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite polytopal complexes and their carrier maps -/

noncomputable section
open Set Filter Topology AffineMap
namespace Langlands.Topology.Polyhedral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continue a ray from `y` a little past a relative interior point `x`. -/
theorem extend_ray {A : Set V} {x y : V} (hx : x ∈ intrinsicInterior ℝ A)
    (hy : y ∈ affineSpan ℝ A) : ∀ᶠ t : ℝ in 𝓝 1, lineMap y x t ∈ A := by
  obtain ⟨u, hu, rfl⟩ := mem_intrinsicInterior.mp hx
  let f : ℝ → affineSpan ℝ A := fun t => ⟨lineMap y (u : V) t, lineMap_mem t hy u.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (lineMap (k := ℝ) y (u : V)).continuous_of_finiteDimensional
  have h : f 1 = u := Subtype.ext (lineMap_apply_one y (u : V))
  have h' : (Subtype.val ⁻¹' A : Set (affineSpan ℝ A)) ∈ 𝓝 (f 1) := by
    rw [h]; exact mem_interior_iff_mem_nhds.mp hu
  exact hf.continuousAt.preimage_mem_nhds h'

theorem extend_segment {A : Set V} {x y : V} (hx : x ∈ intrinsicInterior ℝ A)
    (hy : y ∈ affineSpan ℝ A) : ∃ z ∈ A, x ∈ openSegment ℝ y z := by
  obtain ⟨t, ht, h⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
    ((extend_ray hx hy).filter_mono nhdsWithin_le_nhds)).exists
  have hpos := zero_lt_one.trans ht
  refine ⟨_, h, ?_⟩
  have h' := lineMap_mem_openSegment ℝ y (lineMap y x t)
    (show t⁻¹ ∈ Ioo (0 : ℝ) 1 from ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ ht⟩)
  rwa [lineMap_lineMap_right, inv_mul_cancel₀ hpos.ne', lineMap_apply_one] at h'

/-- An extreme set meeting the relative interior contains the whole set. -/
theorem extreme_full {A B : Set V} {x : V} (he : IsExtreme ℝ A B)
    (hx : x ∈ intrinsicInterior ℝ A) (hb : x ∈ B) : A ⊆ B := by
  intro y hy
  obtain ⟨z, hz, h⟩ := extend_segment hx (subset_affineSpan ℝ _ hy)
  exact he.left_mem_of_mem_openSegment hy hz hb h

theorem convex_region {A : Set V} (hc : Convex ℝ A) : Convex ℝ (intrinsicInterior ℝ A) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with h|ha
  · subst a; simp_all
  rcases hb.eq_or_lt with h|hb
  · subst b; simp_all
  exact hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (subset_intrinsicClosure (intrinsicInterior_subset hy)) ⟨a,b,ha,hb,hab,rfl⟩

variable [FiniteDimensional ℝ V]

theorem closure_region {A : Set V} (hc : Convex ℝ A) (hcl : IsClosed A) (hne : A.Nonempty) :
    closure (intrinsicInterior ℝ A) = A := by
  refine subset_antisymm (closure_minimal intrinsicInterior_subset hcl) ?_
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hc
  intro y hy
  apply closure_mono (hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
    (subset_intrinsicClosure hy))
  rw [closure_openSegment]
  exact right_mem_segment _ _ _

/-- A finite complex specified by its closed, nonempty cells. Intersections are
extreme in both cells. Every point belongs to a relatively open cell. -/
@[ext]
structure Complex (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] where
  cells : Set (Set V)
  finite : cells.Finite
  nonempty : ∀ A ∈ cells, A.Nonempty
  convex : ∀ A ∈ cells, Convex ℝ A
  compact : ∀ A ∈ cells, IsCompact A
  inter : ∀ A ∈ cells, ∀ B ∈ cells, IsExtreme ℝ A (A ∩ B)
  cover : ∀ A ∈ cells, ∀ x ∈ A, ∃ B ∈ cells, x ∈ intrinsicInterior ℝ B

namespace Complex

/-- The face poset, with arrows from a face to a coface. -/
abbrev Face (K : Complex V) := ↥K.cells

instance (K : Complex V) : Fintype K.Face := K.finite.fintype

/-- Underlying point set. -/
def support (K : Complex V) : Set V := ⋃₀ K.cells

variable {K : Complex V}
namespace Face

/-- The relatively open face. -/
def region (F : K.Face) : Set V := intrinsicInterior ℝ F.val

/-- Affine dimension of the face. -/
def dim (F : K.Face) : ℕ := Module.finrank ℝ (vectorSpan ℝ F.val)

theorem nonempty (F : K.Face) : F.val.Nonempty := K.nonempty _ F.property

theorem convex (F : K.Face) : Convex ℝ F.val := K.convex _ F.property

theorem compact (F : K.Face) : IsCompact F.val := K.compact _ F.property

theorem region_nonempty (F : K.Face) : F.region.Nonempty := F.nonempty.intrinsicInterior F.convex

theorem region_convex (F : K.Face) : Convex ℝ F.region := convex_region F.convex

theorem region_subset (F : K.Face) : F.region ⊆ F.val := intrinsicInterior_subset

theorem subset_support (F : K.Face) : F.val ⊆ K.support := subset_sUnion_of_mem F.property

@[simp] theorem closure_region_eq (F : K.Face) : closure F.region = F.val :=
  closure_region F.convex F.compact.isClosed F.nonempty

variable {F G : K.Face} {x : V}

theorem le_of_mem (hx : x ∈ F.region) (hy : x ∈ G.val) : F ≤ G :=
  fun _ h => (extreme_full (K.inter _ F.property _ G.property) hx ⟨F.region_subset hx,hy⟩ h).2

theorem eq_of_mem (hx : x ∈ F.region) (hy : x ∈ G.region) : F = G :=
  le_antisymm (le_of_mem hx (G.region_subset hy)) (le_of_mem hy (F.region_subset hx))

theorem eq_of_subset (h : F.region ⊆ G.region) : F = G :=
  let ⟨_,hx⟩ := F.region_nonempty
  eq_of_mem hx (h hx)

theorem le_iff : F ≤ G ↔ F.region ⊆ closure G.region := by
  rw [closure_region_eq]
  exact ⟨fun h => F.region_subset.trans h, fun h =>
    let ⟨_,hx⟩ := F.region_nonempty
    le_of_mem hx (h hx)⟩

theorem extreme (h : F ≤ G) : IsExtreme ℝ G.val F.val := by
  simpa only [inter_eq_self_of_subset_right (show F.val ⊆ G.val from h)] using
    K.inter _ G.property _ F.property

end Face

theorem mem_support {x : V} : x ∈ K.support ↔ ∃ F : K.Face, x ∈ F.region := by
  constructor
  · rintro ⟨A,hA,hx⟩
    obtain ⟨B,hB,h⟩ := K.cover _ hA _ hx
    exact ⟨⟨B,hB⟩,h⟩
  · rintro ⟨F,h⟩; exact F.subset_support (F.region_subset h)

/-- Every nonempty convex face of a cell occurs. -/
theorem mem_of_extreme (F : K.Face) {A : Set V} (hne : A.Nonempty)
    (hc : Convex ℝ A) (he : IsExtreme ℝ F.val A) : A ∈ K.cells := by
  obtain ⟨x,hx⟩ := hne.intrinsicInterior hc
  have hxA := intrinsicInterior_subset hx
  obtain ⟨G,hG⟩ := mem_support.mp (F.subset_support (he.subset hxA))
  have hGF := Face.le_of_mem hG (he.subset hxA)
  have hAG := he.inter (Face.extreme hGF)
  have hGA : G.val ⊆ A := fun _ h => (extreme_full
    (hAG.mono hGF inter_subset_right) hG ⟨hxA,G.region_subset hG⟩ h).1
  have hAG' : A ⊆ G.val := fun _ h => (extreme_full
    (hAG.mono he.subset inter_subset_left) hx ⟨hxA,G.region_subset hG⟩ h).2
  rw [subset_antisymm hAG' hGA]; exact G.property

theorem Face.vertices_finite (F : K.Face) : (F.val.extremePoints ℝ).Finite := by
  apply (K.finite.preimage (f := fun x => ({x} : Set V)) (fun _ _ _ _ h => singleton_injective h)).subset
  intro x hx
  exact mem_of_extreme F (singleton_nonempty _) (convex_singleton _) (isExtreme_singleton.mpr hx)

theorem Face.hull_vertices (F : K.Face) : convexHull ℝ (F.val.extremePoints ℝ) = F.val := by
  rw [← (F.vertices_finite.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints F.compact F.convex

end Complex

open Langlands.Topology.Polyhedral.Complex

/-- A subdivision of `K` by `L`, specified only by coverage and containment. -/
structure Refines (L K : Complex V) : Prop where
  support_eq : L.support = K.support
  contains : ∀ C : L.Face, ∃ F : K.Face, C.region ⊆ F.region

namespace Refines
variable {K L M : Complex V}

/-- The unique old open face containing each new one. -/
def carrier (h : Refines L K) : L.Face →o K.Face where
  toFun C := (h.contains C).choose
  monotone' := by
    intro C D hCD
    obtain ⟨x,hx⟩ := C.region_nonempty
    apply Face.le_of_mem ((h.contains C).choose_spec hx)
    rw [← Face.closure_region_eq]
    exact closure_mono (h.contains D).choose_spec (Face.le_iff.mp hCD hx)

theorem subset_carrier (h : Refines L K) (C : L.Face) : C.region ⊆ (h.carrier C).region :=
  (h.contains C).choose_spec

theorem carrier_eq (h : Refines L K) {C : L.Face} {F : K.Face} :
    h.carrier C = F ↔ C.region ⊆ F.region := by
  refine ⟨fun he => he ▸ h.subset_carrier C, fun hs => ?_⟩
  obtain ⟨_,hx⟩ := C.region_nonempty
  exact Face.eq_of_mem (h.subset_carrier C hx) (hs hx)

theorem carrier_surjective (h : Refines L K) : Function.Surjective h.carrier := by
  intro F
  obtain ⟨x,hx⟩ := F.region_nonempty
  obtain ⟨C,hC⟩ := mem_support.mp (h.support_eq.symm ▸ F.subset_support (F.region_subset hx) : x ∈ L.support)
  exact ⟨C, Face.eq_of_mem (h.subset_carrier C hC) hx⟩

protected theorem refl (K : Complex V) : Refines K K := ⟨rfl, fun F => ⟨F,subset_rfl⟩⟩

protected theorem trans (g : Refines M L) (h : Refines L K) : Refines M K :=
  ⟨g.support_eq.trans h.support_eq, fun C => ⟨_, (g.subset_carrier C).trans (h.subset_carrier _)⟩⟩

@[simp] theorem carrier_refl (K : Complex V) : (Refines.refl K).carrier = OrderHom.id := by
  apply DFunLike.ext
  intro C
  exact (Refines.refl K).carrier_eq.mpr subset_rfl

theorem carrier_trans (g : Refines M L) (h : Refines L K) :
    (g.trans h).carrier = h.carrier.comp g.carrier := by
  apply DFunLike.ext
  intro C
  exact (g.trans h).carrier_eq.mpr ((g.subset_carrier C).trans (h.subset_carrier _))

/-- Closed containment is equivalent to the corresponding carrier inequality. -/
theorem carrier_le (h : Refines L K) {C : L.Face} {F : K.Face} :
    h.carrier C ≤ F ↔ C.val ⊆ F.val := by
  constructor
  · intro he
    have hi := closure_mono (h.subset_carrier C)
    rw [Face.closure_region_eq, Face.closure_region_eq] at hi
    exact hi.trans he
  · intro hs
    obtain ⟨_,hx⟩ := C.region_nonempty
    exact Face.le_of_mem (h.subset_carrier C hx) (hs (C.region_subset hx))

end Refines

namespace Complex
variable {K L : Complex V}

/-- Keep the cells lying in a given set. -/
def restrict (K : Complex V) (s : Set V) : Complex V where
  cells := {A ∈ K.cells | A ⊆ s}
  finite := K.finite.sep _
  nonempty _ h := K.nonempty _ h.1
  convex _ h := K.convex _ h.1
  compact _ h := K.compact _ h.1
  inter _ h _ h' := K.inter _ h.1 _ h'.1
  cover A h x hx := by
    obtain ⟨B,hB,hxB⟩ := K.cover _ h.1 _ hx
    have hBA : (⟨B,hB⟩ : K.Face) ≤ ⟨A,h.1⟩ := Face.le_of_mem hxB hx
    exact ⟨B,⟨hB,Subset.trans hBA h.2⟩,hxB⟩

/-- Faces of the restriction as faces of the ambient complex. -/
def inclusion (K : Complex V) (s : Set V) : (K.restrict s).Face ↪o K.Face where
  toFun F := ⟨F.val,F.property.1⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun G : K.Face => G.val) h)
  map_rel_iff' := Iff.rfl

theorem support_restrict (h : Refines L K) (F : K.Face) : (L.restrict F.val).support = F.val := by
  refine subset_antisymm (sUnion_subset fun _ hA => hA.2) fun x hx => ?_
  have hxL : x ∈ L.support := h.support_eq.symm ▸ F.subset_support hx
  obtain ⟨C,hC⟩ := mem_support.mp hxL
  have hle : h.carrier C ≤ F := Face.le_of_mem (h.subset_carrier C hC) hx
  exact ⟨_,⟨C.property, h.carrier_le.mp hle⟩,C.region_subset hC⟩

end Complex

namespace Refines
variable {K L : Complex V}

theorem restrict (h : Refines L K) (F : K.Face) :
    Refines (L.restrict F.val) (K.restrict F.val) := by
  refine ⟨(support_restrict h F).trans (support_restrict (Refines.refl K) F).symm, fun C => ?_⟩
  let D := L.inclusion F.val C
  have hle : h.carrier D ≤ F := h.carrier_le.mpr C.property.2
  exact ⟨⟨_,(h.carrier D).property,hle⟩,h.subset_carrier D⟩

theorem carrier_restrict (h : Refines L K) (F : K.Face) (C : (L.restrict F.val).Face) :
    h.carrier (L.inclusion F.val C) = K.inclusion F.val ((h.restrict F).carrier C) :=
  h.carrier_eq.mpr ((h.restrict F).subset_carrier C)

end Refines
end Langlands.Topology.Polyhedral
