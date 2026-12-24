import Langlands.Topology.Polyhedral.Cut
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
open Set AffineMap Filter Topology
open scoped Classical Pointwise
namespace Langlands.Topology.Polyhedral
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K L M : Complex V}

/-- Strict separation from zero on the relative interior. -/
theorem separate_zero {A : Set V} (hc : Convex ℝ A) (hz : (0 : V) ∉ A) :
    ∃ l : V →ₗ[ℝ] ℝ, ∀ x ∈ intrinsicInterior ℝ A, l x < 0 := by
  by_cases h : (0 : V) ∈ affineSpan ℝ A
  · let U := (affineSpan ℝ A).direction
    have hu : (affineSpan ℝ A : Set V) = (U : Set V) := by
      unfold U
      rw [AffineSubspace.coe_direction_eq_vsub_set_right h]
      simp
    let B := (Subtype.val ⁻¹' A : Set U)
    have hb : Convex ℝ B := hc.linear_preimage U.subtype
    have h0 : (0 : U) ∉ interior B := fun hmem => hz (show (0 : U) ∈ B from interior_subset hmem)
    obtain ⟨l,hl⟩ := geometric_hahn_banach_open_point hb.interior isOpen_interior h0
    obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr U.subtype_injective)
    refine ⟨l.toLinearMap.comp g, fun x hx => ?_⟩
    change x ∈ (Subtype.val : ↥(affineSpan ℝ A : Set V) → V) ''
      interior ((Subtype.val : ↥(affineSpan ℝ A : Set V) → V) ⁻¹' A) at hx
    rw [hu] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change l ((g.comp U.subtype) y) < 0
    rw [hg]
    simpa using hl y hy
  · obtain ⟨l,t,hl,ht⟩ := geometric_hahn_banach_closed_point (affineSpan ℝ A).convex
      (affineSpan ℝ A).closed_of_finiteDimensional h
    rw [map_zero] at ht
    exact ⟨l.toLinearMap, fun x hx => (hl x (subset_affineSpan ℝ _ (intrinsicInterior_subset hx))).trans ht⟩

omit [FiniteDimensional ℝ V] in
theorem extend_region {A : Set V} {x y : V} (hx : x ∈ intrinsicInterior ℝ A)
    (hy : y ∈ A) : ∀ᶠ t : ℝ in 𝓝 1, lineMap y x t ∈ intrinsicInterior ℝ A := by
  obtain ⟨u,hu,rfl⟩ := mem_intrinsicInterior.mp hx
  let f : ℝ → affineSpan ℝ A := fun t =>
    ⟨lineMap y (u : V) t,lineMap_mem t (subset_affineSpan ℝ _ hy) u.property⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact (lineMap (k := ℝ) y (u : V)).continuous_of_finiteDimensional
  have h : f 1 = u := Subtype.ext (lineMap_apply_one y (u : V))
  exact (hf.continuousAt.eventually (isOpen_interior.mem_nhds (h.symm ▸ hu : f 1 ∈
    interior (Subtype.val ⁻¹' A : Set (affineSpan ℝ A))))).mono fun t ht => ⟨f t,ht,rfl⟩

namespace Complex.Face

theorem sub_region (F G : K.Face) {x y : V} (hx : x ∈ F.region) (hy : y ∈ G.region) :
    x - y ∈ intrinsicInterior ℝ (F.region - G.region) := by
  have hc := F.region_convex.sub G.region_convex
  obtain ⟨z,hz⟩ := (F.region_nonempty.sub G.region_nonempty).intrinsicInterior hc
  obtain ⟨u,hu,v,hv,he⟩ := Set.mem_sub.mp (intrinsicInterior_subset hz)
  subst z
  obtain ⟨t,ht,h₁,h₂⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
    (((extend_region hx (F.region_subset hu)).and (extend_region hy (G.region_subset hv))).filter_mono
      nhdsWithin_le_nhds)).exists
  have hm : lineMap (u - v) (x - y) t ∈ F.region - G.region :=
    Set.mem_sub.mpr ⟨_,h₁,_,h₂,lineMap_vsub_lineMap u x v y t⟩
  have hpos := zero_lt_one.trans ht
  apply hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hz
    (subset_intrinsicClosure hm)
  have h' := lineMap_mem_openSegment ℝ (u - v) (lineMap (u - v) (x - y) t)
    (show t⁻¹ ∈ Ioo (0 : ℝ) 1 from ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ ht⟩)
  rwa [lineMap_lineMap_right, inv_mul_cancel₀ hpos.ne', lineMap_apply_one] at h'

/-- One affine form distinguishes two distinct open faces by sign. -/
theorem separate (F G : K.Face) (hne : F ≠ G) : ∃ f : V →ᵃ[ℝ] ℝ,
    ∀ x ∈ F.region, ∀ y ∈ G.region, ∀ s : Side, f x ∈ s.stratum → f y ∉ s.stratum := by
  have hz : (0 : V) ∉ F.region - G.region := by
    intro h
    obtain ⟨x,hx,y,hy,hxy⟩ := Set.mem_sub.mp h
    exact hne (eq_of_mem (sub_eq_zero.mp hxy ▸ hx : y ∈ F.region) hy)
  obtain ⟨l,hl⟩ := separate_zero (F.region_convex.sub G.region_convex) hz
  have hlt (x) (hx : x ∈ F.region) (y) (hy : y ∈ G.region) : l x < l y := by
    have h := hl _ (F.sub_region G hx hy)
    rwa [map_sub,sub_neg] at h
  have hc := l.continuous_of_finiteDimensional
  obtain ⟨p,hp,hmax⟩ := F.compact.exists_isMaxOn F.nonempty hc.continuousOn
  refine ⟨l.toAffineMap - AffineMap.const ℝ V (l p), ?_⟩
  intro x hx y hy s hs hs'
  have h₁ : l x ≤ l p := hmax (F.region_subset hx)
  have h₂ : l p ≤ l y := by
    have hs : F.region ⊆ l ⁻¹' Iic (l y) := fun z hz => (hlt z hz y hy).le
    have hu := closure_minimal hs (isClosed_Iic.preimage hc)
    rw [F.closure_region_eq] at hu
    exact hu hp
  change l x - l p ∈ s.stratum at hs
  change l y - l p ∈ s.stratum at hs'
  have h₃ := hlt _ hx _ hy
  cases s <;> simp [Side.stratum] at hs hs' <;> linarith

end Complex.Face

namespace Complex

theorem separating_family (K : Complex V) : ∃ H : Finset (V →ᵃ[ℝ] ℝ),
    ∀ (F G : K.Face) (x y : V), x ∈ F.region → y ∈ G.region → SameSigns H x y → F = G := by
  have h (F G : K.Face) : ∃ f : V →ᵃ[ℝ] ℝ,
      F ≠ G → ∀ x ∈ F.region, ∀ y ∈ G.region, ∀ s : Side, f x ∈ s.stratum → f y ∉ s.stratum := by
    by_cases hn : F = G
    · exact ⟨0,fun h => (h hn).elim⟩
    obtain ⟨f,hf⟩ := F.separate G hn
    exact ⟨f,fun _ => hf⟩
  choose f hf using h
  refine ⟨Finset.univ.image (fun p : K.Face × K.Face => f p.1 p.2), ?_⟩
  intro F G x y hx hy hs
  by_contra hn
  obtain ⟨s,h⟩ := Side.exists_side (f F G x)
  exact hf F G hn x hx y hy s h (hs (f F G) (Finset.mem_image.mpr ⟨(F,G),Finset.mem_univ _,rfl⟩) s h)

end Complex

namespace Refines

/-- Summing over the fine fibres first. -/
theorem Balanced.fiber_sum {g : Refines M L} (hg : g.Balanced) (h : Refines L K) (F : K.Face) :
    (∑ C : M.Face with (g.trans h).carrier C = F, (-1 : ℤ) ^ C.dim) =
      ∑ D : L.Face with h.carrier D = F, (-1 : ℤ) ^ D.dim := by
  rw [carrier_trans g h]
  let s := Finset.univ.filter fun C : M.Face => h.carrier (g.carrier C) = F
  let t := Finset.univ.filter fun D : L.Face => h.carrier D = F
  have hm : ∀ C ∈ s, g.carrier C ∈ t := fun C hc =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2⟩
  change (∑ C ∈ s, (-1 : ℤ) ^ C.dim) = ∑ D ∈ t, (-1 : ℤ) ^ D.dim
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun D hD => ?_
  have he : s.filter (fun C => g.carrier C = D) = Finset.univ.filter (fun C => g.carrier C = D) := by
    ext C
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right,fun hd => ⟨by rw [hd]; exact (Finset.mem_filter.mp hD).2,hd⟩⟩
  rw [he]; exact hg D

theorem Balanced.trans {g : Refines M L} {h : Refines L K} (hg : g.Balanced) (hh : h.Balanced) :
    (g.trans h).Balanced := fun F => (hg.fiber_sum h F).trans (hh F)

theorem ByCuts.insert {h : Refines L K} {H : Finset (V →ᵃ[ℝ] ℝ)} (hh : h.ByCuts H)
    (f : V →ᵃ[ℝ] ℝ) : ((L.cut_refines f).trans h).ByCuts (insert f H) := by
  intro C x hx
  obtain ⟨s,_,_,he⟩ := Complex.cut_carrier C
  rw [he] at hx
  rw [he,hh _ x hx.1,carrier_trans (L.cut_refines f) h]
  ext y
  constructor
  · rintro ⟨⟨hy,hs⟩,hf⟩
    refine ⟨hy,fun l hl t ht => ?_⟩
    rcases Finset.mem_insert.mp hl with hl|hl
    · subst l
      have hs : f x ∈ s.stratum := hx.2
      rw [Side.unique ht hs]
      exact hf
    exact hs _ hl _ ht
  · rintro ⟨hy,hs⟩
    exact ⟨⟨hy,fun l hl => hs l (Finset.mem_insert_of_mem hl)⟩,hs f (Finset.mem_insert_self ..) s hx.2⟩

/-- Iterating one-form cuts preserves the full sign description and balance. -/
theorem finite_cuts (K : Complex V) (H : Finset (V →ᵃ[ℝ] ℝ)) :
    ∃ M : Complex V, ∃ h : Refines M K, h.ByCuts H ∧ h.Balanced := by
  induction H using Finset.induction_on with
  | empty =>
    refine ⟨K,Refines.refl K,?_,?_⟩
    · intro C x hx
      simp [SameSigns]
    · intro F
      simp [Finset.sum_filter]
  | @insert f H _ ih =>
    obtain ⟨L,h,hh,hb⟩ := ih
    exact ⟨_,_,hh.insert f,(L.cut_balanced f).trans hb⟩

theorem ByCuts.global {h : Refines M K} {H : Finset (V →ᵃ[ℝ] ℝ)} (hh : h.ByCuts H)
    (hs : ∀ (F G : K.Face) (x y : V), x ∈ F.region → y ∈ G.region → SameSigns H x y → F = G)
    (C : M.Face) {x : V} (hx : x ∈ C.region) :
    C.region = {y ∈ K.support | SameSigns H x y} := by
  rw [hh C x hx]
  ext y
  constructor
  · exact fun hy => ⟨(h.carrier C).subset_support ((h.carrier C).region_subset hy.1),hy.2⟩
  · rintro ⟨hy,he⟩
    obtain ⟨G,hG⟩ := Complex.mem_support.mp hy
    rw [hs _ G _ _ (h.subset_carrier C hx) hG he]
    exact ⟨hG,he⟩

/-- A common cut, balanced over each of the two old complexes. -/
theorem common (he : K.support = L.support) : ∃ (H : Finset (V →ᵃ[ℝ] ℝ)) (M : Complex V)
    (h : Refines M K) (g : Refines M L), h.ByCuts H ∧ g.ByCuts H ∧ h.Balanced ∧ g.Balanced := by
  obtain ⟨A,hA⟩ := K.separating_family
  obtain ⟨B,hB⟩ := L.separating_family
  let H := A ∪ B
  obtain ⟨M,h,hh,hb⟩ := finite_cuts K H
  obtain ⟨N,g,hg,gb⟩ := finite_cuts L H
  have heq (C : M.Face) (D : N.Face) (x : V) (hx : x ∈ C.region) (hy : x ∈ D.region) : C.val = D.val := by
    have h₁ := hh.global (fun F G x y hf hg hs => hA _ _ x y hf hg fun f hf =>
      hs f (Finset.mem_union_left _ hf)) C hx
    have h₂ := hg.global (fun F G x y hf hg hs => hB _ _ x y hf hg fun f hf =>
      hs f (Finset.mem_union_right _ hf)) D hy
    rw [← C.closure_region_eq,← D.closure_region_eq,h₁,h₂,he]
  have hs := h.support_eq.trans (he.trans g.support_eq.symm)
  have heMN : M = N := by
    apply Complex.ext
    ext P
    constructor
    · intro hp
      let C : M.Face := ⟨P,hp⟩
      obtain ⟨x,hx⟩ := C.region_nonempty
      obtain ⟨D,hy⟩ := Complex.mem_support.mp (hs ▸ C.subset_support (C.region_subset hx) : x ∈ N.support)
      change C.val ∈ N.cells
      rw [heq C D x hx hy]; exact D.property
    · intro hp
      let D : N.Face := ⟨P,hp⟩
      obtain ⟨x,hy⟩ := D.region_nonempty
      obtain ⟨C,hx⟩ := Complex.mem_support.mp (hs.symm ▸ D.subset_support (D.region_subset hy) : x ∈ M.support)
      change D.val ∈ M.cells
      rw [← heq C D x hx hy]; exact C.property
  subst N
  exact ⟨H,M,h,g,hh,hg,hb,gb⟩

theorem balanced (r : Refines L K) : r.Balanced := by
  obtain ⟨H,M,h,g,_,_,hb,gb⟩ := common r.support_eq.symm
  intro F
  exact (gb.fiber_sum r F).symm.trans (hb F)

end Refines

theorem subdivision : SubdivisionStatement := by
  intro V _ _ _ K L
  refine ⟨fun H => ?_,fun he => ?_,Refines.balanced⟩
  · obtain ⟨M,h,hh,_⟩ := Refines.finite_cuts K H
    exact ⟨M,h,hh⟩
  · obtain ⟨H,M,h,g,hh,hg,_,_⟩ := Refines.common he
    exact ⟨H,M,h,g,hh,hg⟩

end Langlands.Topology.Polyhedral
