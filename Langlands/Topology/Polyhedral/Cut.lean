import Langlands.Topology.Polyhedral.Subdivision
import Mathlib.Tactic.Linarith

/-! # Cutting a complex by one affine form -/

noncomputable section
open Set Filter Topology AffineMap
open scoped Classical
namespace Langlands.Topology.Polyhedral

namespace Side

def block : Side → Set ℝ
  | .neg => Iic 0
  | .wall => {0}
  | .pos => Ici 0

theorem exists_side (r : ℝ) : ∃ s : Side, r ∈ s.stratum := by
  rcases lt_trichotomy r 0 with h|h|h
  · exact ⟨.neg,h⟩
  · exact ⟨.wall,h⟩
  · exact ⟨.pos,h⟩

theorem unique {r : ℝ} {s t : Side} (hs : r ∈ s.stratum) (ht : r ∈ t.stratum) : s = t := by
  cases s <;> cases t <;> simp [stratum] at * <;> linarith

theorem stratum_subset (s : Side) : s.stratum ⊆ s.block := by
  cases s
  · exact Iio_subset_Iic_self
  · exact subset_rfl
  · exact Ioi_subset_Ici_self

theorem convex_block (s : Side) : Convex ℝ s.block := by
  cases s
  · exact convex_Iic _
  · exact convex_singleton _
  · exact convex_Ici _

theorem closed_block (s : Side) : IsClosed s.block := by
  cases s
  · exact isClosed_Iic
  · exact isClosed_singleton
  · exact isClosed_Ici

theorem mix {s : Side} {x y z : ℝ} (hx : x ∈ s.stratum) (hy : y ∈ s.block)
    (hz : z ∈ openSegment ℝ x y) : z ∈ s.stratum := by
  obtain ⟨a,b,ha,hb,_,rfl⟩ := hz
  cases s <;> simp [block,stratum] at *
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha hx) (mul_nonpos_of_nonneg_of_nonpos hb.le hy)
  · simp [hx,hy]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb.le hy)

theorem extreme {s t : Side} {x y z : ℝ} (hx : x ∈ s.block) (hy : y ∈ s.block)
    (hz : z ∈ t.block) (h : z ∈ openSegment ℝ x y) : x ∈ t.block := by
  obtain ⟨a,b,ha,hb,_,rfl⟩ := h
  cases s <;> cases t <;> simp [block] at * <;> first | assumption | simp [hx] |
    (by_contra! h; first | nlinarith | (rcases lt_or_gt_of_ne h with h|h <;> nlinarith))

end Side

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Complex V}

omit [FiniteDimensional ℝ V] in
theorem map_openSegment (f : V →ᵃ[ℝ] ℝ) {x y z : V} (h : z ∈ openSegment ℝ x y) :
    f z ∈ openSegment ℝ (f x) (f y) := by
  rw [← image_openSegment]; exact mem_image_of_mem f h

namespace Complex.Face

/-- Closed piece associated with a sign. -/
def piece (F : K.Face) (f : V →ᵃ[ℝ] ℝ) (s : Side) : Set V := F.val ∩ f ⁻¹' s.block

/-- Retain only signs met in the old relative interior. -/
def Meets (F : K.Face) (f : V →ᵃ[ℝ] ℝ) (s : Side) : Prop := ∃ x ∈ F.region, f x ∈ s.stratum

variable {F : K.Face} {f : V →ᵃ[ℝ] ℝ} {s : Side}

theorem piece_convex (F : K.Face) (f : V →ᵃ[ℝ] ℝ) (s : Side) : Convex ℝ (F.piece f s) :=
  F.convex.inter (s.convex_block.affine_preimage f)

theorem piece_compact (F : K.Face) (f : V →ᵃ[ℝ] ℝ) (s : Side) : IsCompact (F.piece f s) :=
  F.compact.inter_right (s.closed_block.preimage f.continuous_of_finiteDimensional)

theorem Meets.nonempty (h : F.Meets f s) : (F.piece f s).Nonempty :=
  let ⟨x,hx,hs⟩ := h
  ⟨x,F.region_subset hx,s.stratum_subset hs⟩

theorem Meets.interior (h : F.Meets f s) :
    intrinsicInterior ℝ (F.piece f s) = F.region ∩ f ⁻¹' s.stratum := by
  obtain ⟨w,hw⟩ := h.nonempty.intrinsicInterior (F.piece_convex f s)
  obtain ⟨u,hu,hs⟩ := h
  ext x
  constructor
  · intro hx
    have hu' : u ∈ F.piece f s := ⟨F.region_subset hu,s.stratum_subset hs⟩
    obtain ⟨z,hz,hh⟩ := extend_segment hx (subset_affineSpan ℝ _ hu')
    exact ⟨F.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hu
      (subset_intrinsicClosure hz.1) hh,Side.mix hs hz.2 (map_openSegment f hh)⟩
  · rintro ⟨hx,hfx⟩
    have h₁ := extend_ray hx (subset_affineSpan ℝ _ (intrinsicInterior_subset hw).1)
    have h₂ : ∀ᶠ t : ℝ in 𝓝 1, f (lineMap w x t) ∈ s.block := by
      have hc : Continuous (fun t : ℝ => f (lineMap w x t)) :=
        f.continuous_of_finiteDimensional.comp (lineMap (k := ℝ) w x).continuous_of_finiteDimensional
      change f x ∈ s.stratum at hfx
      cases s with
      | neg =>
        have he := hc.continuousAt (x := 1) |>.eventually (gt_mem_nhds (a := (0 : ℝ)) (by simpa using (show f x < 0 from hfx)))
        exact he.mono fun _ ht => le_of_lt ht
      | pos =>
        have he := hc.continuousAt (x := 1) |>.eventually (lt_mem_nhds (a := (0 : ℝ)) (by simpa using (show 0 < f x from hfx)))
        exact he.mono fun _ ht => le_of_lt ht
      | wall =>
        have hw' : f w = 0 := (intrinsicInterior_subset hw).2
        have hx' : f x = 0 := hfx
        exact Eventually.of_forall fun t => by simp [Side.block,apply_lineMap,hw',hx']
    obtain ⟨t,ht,hA,hS⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
      ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
    have hpos := zero_lt_one.trans ht
    apply (F.piece_convex f s).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hw
      (subset_intrinsicClosure (show lineMap w x t ∈ F.piece f s from ⟨hA,hS⟩))
    have h' := lineMap_mem_openSegment ℝ w (lineMap w x t)
      (show t⁻¹ ∈ Ioo (0 : ℝ) 1 from ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ ht⟩)
    rwa [lineMap_lineMap_right, inv_mul_cancel₀ hpos.ne', lineMap_apply_one] at h'

end Complex.Face

namespace Complex
open Langlands.Topology.Polyhedral.Complex.Face

/-- The actual closed cells cut out by one affine hyperplane. -/
def cut (K : Complex V) (f : V →ᵃ[ℝ] ℝ) : Complex V where
  cells := {A | ∃ (F : K.Face) (s : Side), F.Meets f s ∧ A = F.piece f s}
  finite := by
    apply (finite_range (fun p : K.Face × Side => p.1.piece f p.2)).subset
    rintro _ ⟨F,s,_,rfl⟩; exact ⟨(F,s),rfl⟩
  nonempty := by rintro _ ⟨F,s,h,rfl⟩; exact h.nonempty
  compact := by rintro _ ⟨F,s,_,rfl⟩; exact F.piece_compact f s
  convex := by rintro _ ⟨F,s,_,rfl⟩; exact F.piece_convex f s
  inter := by
    rintro _ ⟨F,s,_,rfl⟩ _ ⟨G,t,_,rfl⟩
    refine ⟨inter_subset_left, ?_⟩
    intro x hx y hy z hz h
    exact ⟨hx, ((K.inter _ F.property _ G.property).left_mem_of_mem_openSegment hx.1 hy.1
      ⟨hz.1.1,hz.2.1⟩ h).2, Side.extreme (s := s) (t := t) hx.2 hy.2 hz.2.2 (map_openSegment f h)⟩
  cover := by
    rintro _ ⟨F,s,_,rfl⟩ x hx
    obtain ⟨G,hG⟩ := mem_support.mp (F.subset_support hx.1)
    obtain ⟨t,ht⟩ := Side.exists_side (f x)
    have h : G.Meets f t := ⟨x,hG,ht⟩
    exact ⟨_,⟨G,t,h,rfl⟩,h.interior.symm ▸ (show x ∈ G.region ∩ f ⁻¹' t.stratum from ⟨hG,ht⟩)⟩

variable {f : V →ᵃ[ℝ] ℝ}

theorem cut_face (C : (K.cut f).Face) : ∃ (F : K.Face) (s : Side),
    F.Meets f s ∧ C.val = F.piece f s ∧ C.region = F.region ∩ f ⁻¹' s.stratum := by
  obtain ⟨F,s,h,he⟩ := C.property
  exact ⟨F,s,h,he,by rw [Face.region,he,h.interior]⟩

theorem cut_refines (K : Complex V) (f : V →ᵃ[ℝ] ℝ) : Refines (K.cut f) K := by
  constructor
  · ext x
    rw [mem_support,mem_support]
    constructor
    · rintro ⟨C,hC⟩
      obtain ⟨F,s,_,_,he⟩ := cut_face C
      rw [he] at hC
      exact ⟨F,hC.1⟩
    · rintro ⟨F,hF⟩
      obtain ⟨s,hs⟩ := Side.exists_side (f x)
      have h : F.Meets f s := ⟨x,hF,hs⟩
      refine ⟨⟨_,F,s,h,rfl⟩,?_⟩
      change x ∈ intrinsicInterior ℝ (F.piece f s)
      rw [h.interior]; exact ⟨hF,hs⟩
  · intro C
    obtain ⟨F,s,_,_,he⟩ := cut_face C
    exact ⟨F,by rw [he]; exact inter_subset_left⟩

theorem cut_carrier (C : (K.cut f).Face) : ∃ s : Side,
    let F := (K.cut_refines f).carrier C
    F.Meets f s ∧ C.val = F.piece f s ∧ C.region = F.region ∩ f ⁻¹' s.stratum := by
  obtain ⟨F,s,h,hv,he⟩ := cut_face C
  have hc : (K.cut_refines f).carrier C = F :=
    (K.cut_refines f).carrier_eq.mpr (by rw [he]; exact inter_subset_left)
  exact ⟨s,by rw [hc]; exact ⟨h,hv,he⟩⟩

end Complex
end Langlands.Topology.Polyhedral

namespace Langlands.Topology.Polyhedral.Complex.Face
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Complex V} {F : K.Face} {f : V →ᵃ[ℝ] ℝ} {s : Side}

/-- Directions along which the open sign is locally unchanged lie in the span of the piece. -/
theorem Meets.direction (h : F.Meets f s) {v : V} (hv : v ∈ vectorSpan ℝ F.val)
    (hw : s = .wall → f.linear v = 0) : v ∈ vectorSpan ℝ (F.piece f s) := by
  obtain ⟨x,hx,hfx⟩ := h
  have hx' : x ∈ F.piece f s := ⟨F.region_subset hx,s.stratum_subset hfx⟩
  rw [← direction_affineSpan] at hv
  have ha := extend_ray hx (AffineSubspace.vadd_mem_of_mem_direction hv
    (subset_affineSpan ℝ _ hx'.1))
  have hb : ∀ᶠ t : ℝ in 𝓝 1, f (lineMap (v +ᵥ x) x t) ∈ s.block := by
    have hc : Continuous (fun t : ℝ => f (lineMap (v +ᵥ x) x t)) :=
      f.continuous_of_finiteDimensional.comp (lineMap (k := ℝ) (v +ᵥ x) x).continuous_of_finiteDimensional
    cases s with
    | neg =>
      have he := hc.continuousAt (x := 1) |>.eventually (gt_mem_nhds (a := (0 : ℝ)) (by simpa using (show f x < 0 from hfx)))
      exact he.mono fun _ ht => le_of_lt ht
    | pos =>
      have he := hc.continuousAt (x := 1) |>.eventually (lt_mem_nhds (a := (0 : ℝ)) (by simpa using (show 0 < f x from hfx)))
      exact he.mono fun _ ht => le_of_lt ht
    | wall =>
      have hx0 : f x = 0 := hfx
      exact Eventually.of_forall fun t => by rw [apply_lineMap,AffineMap.map_vadd,hw rfl,zero_vadd,lineMap_same_apply]; exact hx0
  obtain ⟨t,ht,hA,hS⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
    ((ha.and hb).filter_mono nhdsWithin_le_nhds)).exists
  have hm : lineMap (v +ᵥ x) x t ∈ F.piece f s := ⟨hA,hS⟩
  have hd := vsub_mem_vectorSpan ℝ hm hx'
  rw [lineMap_apply_module, vadd_eq_add, vsub_eq_sub, smul_add, add_assoc, ← add_smul,
    sub_add_cancel, one_smul, add_sub_cancel_right] at hd
  exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr ht.ne)).mp hd

theorem Meets.span_side (h : F.Meets f s) (hs : s ≠ .wall) :
    vectorSpan ℝ (F.piece f s) = vectorSpan ℝ F.val :=
  le_antisymm (vectorSpan_mono ℝ inter_subset_left) fun _ hv => h.direction hv (fun he => (hs he).elim)

theorem Meets.span_wall (h : F.Meets f .wall) :
    vectorSpan ℝ (F.piece f .wall) = vectorSpan ℝ F.val ⊓ LinearMap.ker f.linear := by
  refine le_antisymm (le_inf (vectorSpan_mono ℝ inter_subset_left) ?_)
    (fun _ hv => h.direction hv.1 (fun _ => hv.2))
  obtain ⟨x,hx⟩ := h.nonempty
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx,Submodule.span_le]
  rintro _ ⟨y,hy,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,linear_apply_vsub, vsub_eq_sub, show f y = 0 from hy.2,
    show f x = 0 from hx.2, sub_self]

theorem Meets.dim_wall (h : F.Meets f .wall) (hp : F.Meets f .pos) :
    Module.finrank ℝ (vectorSpan ℝ (F.piece f .wall)) + 1 = F.dim := by
  let U := vectorSpan ℝ F.val
  let l := f.linear.domRestrict U
  obtain ⟨x,hx,h0⟩ := h
  obtain ⟨y,hy,h1⟩ := hp
  let v : U := ⟨y -ᵥ x, vsub_mem_vectorSpan ℝ (F.region_subset hy) (F.region_subset hx)⟩
  have hn : l v ≠ 0 := by
    change f.linear (y -ᵥ x) ≠ 0
    rw [linear_apply_vsub,vsub_eq_sub,show f x = 0 from h0,sub_zero]
    exact (show 0 < f y from h1).ne'
  have ht : LinearMap.range l = ⊤ := by
    apply LinearMap.range_eq_top_of_surjective
    intro r
    exact ⟨(r / l v) • v,by rw [_root_.map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]⟩
  have hh := l.finrank_range_add_finrank_ker
  rw [ht,finrank_top,Module.finrank_self,← Submodule.finrank_map_subtype_eq U (LinearMap.ker l),
    show LinearMap.ker l = _ from LinearMap.ker_domRestrict U f.linear,Submodule.map_comap_subtype] at hh
  rw [Meets.span_wall (show F.Meets f .wall from ⟨x,hx,h0⟩),add_comm]
  exact hh

end Langlands.Topology.Polyhedral.Complex.Face

namespace Langlands.Topology.Polyhedral.Complex
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Complex V} {F : K.Face} {f : V →ᵃ[ℝ] ℝ} {s : Side}

/-- A wall hit in the relative interior has points on both sides unless it contains the face. -/
theorem Face.cut_cases (F : K.Face) (f : V →ᵃ[ℝ] ℝ) :
    (∃ s : Side, ∀ x ∈ F.region, f x ∈ s.stratum) ∨ ∀ s : Side, F.Meets f s := by
  by_cases hn : F.Meets f .neg
  · by_cases hp : F.Meets f .pos
    · obtain ⟨x,hx,hfx⟩ := hn
      obtain ⟨y,hy,hfy⟩ := hp
      have hz := F.region_convex.isPreconnected.intermediate_value hx hy
        f.continuous_of_finiteDimensional.continuousOn
        (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨le_of_lt hfx,le_of_lt hfy⟩)
      obtain ⟨z,hz,he⟩ := hz
      right
      rintro (_|_|_)
      · exact ⟨x,hx,hfx⟩
      · exact ⟨z,hz,he⟩
      · exact ⟨y,hy,hfy⟩
    · left
      obtain ⟨y,hy,hfy⟩ := hn
      refine ⟨.neg, fun x hx => ?_⟩
      change f y < 0 at hfy
      change f x < 0
      by_contra! h
      obtain ⟨z,hz,hs⟩ := extend_segment hx (subset_affineSpan ℝ _ (F.region_subset hy))
      obtain ⟨a,b,ha,hb,_,he⟩ := map_openSegment f hs
      rw [smul_eq_mul,smul_eq_mul] at he
      have hz' : 0 < f z := by nlinarith
      have hm := lineMap_mem_openSegment ℝ x z (show (2 : ℝ)⁻¹ ∈ Ioo 0 1 from by constructor <;> norm_num)
      exact hp ⟨_,F.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
        (subset_intrinsicClosure hz) hm,by
          change 0 < f _; rw [apply_lineMap,lineMap_apply_module,smul_eq_mul,smul_eq_mul]; linarith⟩
  · left
    by_cases hp : F.Meets f .pos
    · obtain ⟨y,hy,hfy⟩ := hp
      refine ⟨.pos, fun x hx => ?_⟩
      change 0 < f y at hfy
      change 0 < f x
      by_contra! h
      obtain ⟨z,hz,hs⟩ := extend_segment hx (subset_affineSpan ℝ _ (F.region_subset hy))
      obtain ⟨a,b,ha,hb,_,he⟩ := map_openSegment f hs
      rw [smul_eq_mul,smul_eq_mul] at he
      have hz' : f z < 0 := by nlinarith
      have hm := lineMap_mem_openSegment ℝ x z (show (2 : ℝ)⁻¹ ∈ Ioo 0 1 from by constructor <;> norm_num)
      exact hn ⟨_,F.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx
        (subset_intrinsicClosure hz) hm,by
          change f _ < 0; rw [apply_lineMap,lineMap_apply_module,smul_eq_mul,smul_eq_mul]; linarith⟩
    · exact ⟨.wall, fun x hx => le_antisymm (le_of_not_gt fun he => hp ⟨x,hx,he⟩)
        (le_of_not_gt fun he => hn ⟨x,hx,he⟩)⟩

/-- The face for a nonempty sign piece. -/
def Face.Meets.cell (h : F.Meets f s) : (K.cut f).Face := ⟨_,F,s,h,rfl⟩

theorem Face.Meets.region_cell (h : F.Meets f s) : h.cell.region = F.region ∩ f ⁻¹' s.stratum :=
  h.interior

theorem Face.Meets.carrier_cell (h : F.Meets f s) : (K.cut_refines f).carrier h.cell = F :=
  (K.cut_refines f).carrier_eq.mpr (by rw [h.region_cell]; exact inter_subset_left)

theorem Face.sum_pieces (F : K.Face) (f : V →ᵃ[ℝ] ℝ) :
    (∑ C : (K.cut f).Face with (K.cut_refines f).carrier C = F, (-1 : ℤ) ^ C.dim) =
    ∑ s : Side with F.Meets f s, (-1 : ℤ) ^ Module.finrank ℝ (vectorSpan ℝ (F.piece f s)) := by
  symm
  apply Finset.sum_bij (fun _ h => (Finset.mem_filter.mp h).2.cell)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hs).2.carrier_cell⟩
  · intro s hs t ht he
    have h := (Finset.mem_filter.mp hs).2
    have h' := (Finset.mem_filter.mp ht).2
    obtain ⟨x,hx⟩ := h.cell.region_nonempty
    have hx' : x ∈ h'.cell.region := he ▸ hx
    rw [h.region_cell] at hx
    rw [h'.region_cell] at hx'
    exact Side.unique (r := f x) hx.2 hx'.2
  · intro C hC
    obtain ⟨s,hs,hv,_⟩ := cut_carrier C
    rw [(Finset.mem_filter.mp hC).2] at hs hv
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,Subtype.ext hv.symm⟩
  · intros; rfl

/-- A single cut preserves the signed sum on each carrier fibre. -/
theorem cut_balanced (K : Complex V) (f : V →ᵃ[ℝ] ℝ) : (K.cut_refines f).Balanced := by
  intro F
  rw [F.sum_pieces]
  rcases F.cut_cases f with ⟨s,hs⟩ | h
  · obtain ⟨x,hx⟩ := F.region_nonempty
    have hm : F.Meets f s := ⟨x,hx,hs _ hx⟩
    have hu : Finset.univ.filter (F.Meets f) = {s} := by
      ext t
      rw [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun ⟨_,y,hy,ht⟩ => Side.unique ht (hs _ hy), fun he => ⟨Finset.mem_univ _,he.symm ▸ hm⟩⟩
    have he : F.piece f s = F.val := by
      have hh := closure_region (F.piece_convex f s) (F.piece_compact f s).isClosed hm.nonempty
      rw [hm.interior,inter_eq_self_of_subset_left (show F.region ⊆ f ⁻¹' s.stratum from fun _ hy => hs _ hy),
        F.closure_region_eq] at hh
      exact hh.symm
    rw [hu,Finset.sum_singleton,he]; rfl
  · have hu : Finset.univ.filter (F.Meets f) = {.neg,.wall,.pos} := by
      ext t; cases t <;> simp [h]
    rw [hu,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
      (h .neg).span_side (by decide),(h .pos).span_side (by decide)]
    change (-1 : ℤ) ^ F.dim + ((-1 : ℤ) ^ _ + (-1 : ℤ) ^ F.dim) = (-1 : ℤ) ^ F.dim
    rw [← (h .wall).dim_wall (h .pos),pow_succ]
    ring

end Langlands.Topology.Polyhedral.Complex
