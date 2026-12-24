import Langlands.Topology.Polyhedral.Subdivision

/-! # Affine transport of polyhedral subdivisions -/

noncomputable section
open Set AffineMap
open scoped Classical
namespace Langlands.Topology.Polyhedral

variable {V W U : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

namespace Complex

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem extreme_image (e : V ≃ᵃ[ℝ] W) {A B : Set V} (h : IsExtreme ℝ A B) :
    IsExtreme ℝ (e '' A) (e '' B) := by
  refine ⟨image_mono h.1, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ hs
  have ht : e z ∈ e.toAffineMap '' openSegment ℝ x y := by
    rw [image_openSegment]
    exact hs
  obtain ⟨w,hw,he⟩ := ht
  have : w = z := e.injective he
  exact mem_image_of_mem e (h.left_mem_of_mem_openSegment hx hy hz (this ▸ hw))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem vertices_image (e : V ≃ᵃ[ℝ] W) (A : Set V) :
    (e '' A).extremePoints ℝ = e '' A.extremePoints ℝ := by
  refine Subset.antisymm (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩) ?_
  · simpa [image_image] using extreme_image e.symm (isExtreme_singleton.mpr hy)
  · rintro _ ⟨x,hx,rfl⟩
    simpa using extreme_image e (isExtreme_singleton.mpr hx)

/-- Transport all closed polytopes by an affine equivalence. -/
def map (K : Complex V) (e : V ≃ᵃ[ℝ] W) : Complex W where
  cells := image e '' K.cells
  finite := K.finite.image _
  nonempty := by
    rintro _ ⟨A,hA,rfl⟩
    exact (K.nonempty A hA).image e
  convex := by
    rintro _ ⟨A,hA,rfl⟩
    exact (K.convex A hA).affine_image e.toAffineMap
  compact := by
    rintro _ ⟨A,hA,rfl⟩
    exact (K.compact A hA).image e.toAffineMap.continuous_of_finiteDimensional
  inter := by
    rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
    rw [← image_inter e.injective]
    exact extreme_image e (K.inter A hA B hB)
  cover := by
    rintro _ ⟨A,hA,rfl⟩ _ ⟨x,hx,rfl⟩
    obtain ⟨B,hB,h⟩ := K.cover A hA x hx
    exact ⟨e '' B, ⟨B,hB,rfl⟩, (e.intrinsicInterior_image B).symm ▸ mem_image_of_mem e h⟩

variable (K : Complex V) (e : V ≃ᵃ[ℝ] W)

@[simp] theorem map_refl : K.map (AffineEquiv.refl ℝ V) = K := by
  apply Complex.ext
  change image id '' K.cells = K.cells
  simp

theorem map_trans (f : W ≃ᵃ[ℝ] U) : (K.map e).map f = K.map (e.trans f) := by
  apply Complex.ext
  change image f '' (image e '' K.cells) = image (e.trans f) '' K.cells
  rw [image_image]
  exact congrArg (fun g => g '' K.cells) (funext fun A => image_image f e A)

@[simp] theorem support_map : (K.map e).support = e '' K.support := by
  ext y
  constructor
  · rintro ⟨_,⟨A,hA,rfl⟩,x,hx,rfl⟩
    exact ⟨x,⟨A,hA,hx⟩,rfl⟩
  · rintro ⟨x,⟨A,hA,hx⟩,rfl⟩
    exact ⟨_,⟨A,hA,rfl⟩,x,hx,rfl⟩

theorem map_restrict (s : Set V) : (K.restrict s).map e = (K.map e).restrict (e '' s) := by
  apply Complex.ext
  ext B
  constructor
  · rintro ⟨A,⟨hA,hs⟩,rfl⟩
    exact ⟨⟨A,hA,rfl⟩,image_mono hs⟩
  · rintro ⟨⟨A,hA,rfl⟩,hs⟩
    exact ⟨A,⟨hA,(image_subset_image_iff e.injective).mp hs⟩,rfl⟩

/-- The order isomorphism on faces induced by the affine equivalence. -/
def mapFace : K.Face ≃o (K.map e).Face where
  toEquiv := Equiv.ofBijective
    (fun F : K.Face => (⟨e '' F.val,F.val,F.property,rfl⟩ : (K.map e).Face)) (by
      constructor
      · exact fun _ _ h => Subtype.ext (e.injective.image_injective (congrArg Subtype.val h))
      · rintro ⟨_,A,hA,rfl⟩
        exact ⟨⟨A,hA⟩,rfl⟩)
  map_rel_iff' := image_subset_image_iff e.injective

@[simp] theorem mapFace_val (F : K.Face) : (K.mapFace e F).val = e '' F.val := rfl

@[simp] theorem mapFace_region (F : K.Face) : (K.mapFace e F).region = e '' F.region :=
  e.intrinsicInterior_image F.val

@[simp] theorem mapFace_dim (F : K.Face) : (K.mapFace e F).dim = F.dim := by
  change Module.finrank ℝ (vectorSpan ℝ (e.toAffineMap '' F.val)) = _
  rw [← e.toAffineMap.map_vectorSpan]
  exact e.linear.finrank_map_eq _

theorem Face.dim_point {K : Complex V} {F : K.Face} {x : V} (hx : F.val = {x}) : F.dim = 0 := by
  simp [Face.dim,hx]

end Complex

open Langlands.Topology.Polyhedral.Complex
namespace Refines
variable {K L : Complex V} (h : Refines L K) (e : V ≃ᵃ[ℝ] W)

/-- Transport a refinement by an affine equivalence. -/
theorem map (h : Refines L K) (e : V ≃ᵃ[ℝ] W) : Refines (L.map e) (K.map e) where
  support_eq := by rw [support_map,support_map,h.support_eq]
  contains := by
    intro C
    obtain ⟨D,rfl⟩ := (L.mapFace e).surjective C
    refine ⟨K.mapFace e (h.carrier D), ?_⟩
    rw [mapFace_region,mapFace_region]
    exact image_mono (h.subset_carrier D)

theorem carrier_map (C : L.Face) :
    (h.map e).carrier (L.mapFace e C) = K.mapFace e (h.carrier C) := by
  rw [carrier_eq,mapFace_region,mapFace_region]
  exact image_mono (h.subset_carrier C)

theorem sum_map (F : K.Face) :
    (∑ D : (L.map e).Face with (h.map e).carrier D = K.mapFace e F, (-1 : ℤ) ^ D.dim) =
    ∑ C : L.Face with h.carrier C = F, (-1 : ℤ) ^ C.dim := by
  simp only [Finset.sum_filter]
  symm
  apply Fintype.sum_equiv (L.mapFace e).toEquiv
  intro C
  simp only [OrderIso.coe_toEquiv, h.carrier_map e, mapFace_dim, (K.mapFace e).injective.eq_iff]

theorem balanced_map_iff : (h.map e).Balanced ↔ h.Balanced := by
  unfold Balanced
  rw [(K.mapFace e).surjective.forall]
  simp only [h.sum_map e, mapFace_dim]

theorem point_of_carrier {C : L.Face} {F : K.Face} {x : V} (hx : F.val = {x})
    (hc : h.carrier C = F) : C.val = {x} := by
  have hs := h.carrier_le.mp hc.le
  rw [hx] at hs
  obtain ⟨y,hy⟩ := C.nonempty
  exact Subset.antisymm hs (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hs hy)) ▸ hy))

/-- Over a point there is just one new cell, also a point. -/
theorem sum_point {F : K.Face} {x : V} (hx : F.val = {x}) :
    (∑ C : L.Face with h.carrier C = F, (-1 : ℤ) ^ C.dim) = 1 := by
  obtain ⟨C,hC⟩ := h.carrier_surjective F
  have hp := h.point_of_carrier hx hC
  have he : (Finset.univ.filter fun D : L.Face => h.carrier D = F) = {C} := by
    ext D
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun hd => Subtype.ext ((h.point_of_carrier hx hd).trans hp.symm), fun hd => hd ▸ hC⟩
  rw [he,Finset.sum_singleton,Face.dim_point hp,pow_zero]

end Refines

/-- Move the cutting hyperplanes by pulling the forms back along the inverse. -/
def mapForms (e : V ≃ᵃ[ℝ] W) (H : Finset (V →ᵃ[ℝ] ℝ)) : Finset (W →ᵃ[ℝ] ℝ) :=
  H.image fun f => f.comp e.symm.toAffineMap

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem sameSigns_map (e : V ≃ᵃ[ℝ] W) (H : Finset (V →ᵃ[ℝ] ℝ)) (x y : V) :
    SameSigns (mapForms e H) (e x) (e y) ↔ SameSigns H x y := by
  unfold SameSigns mapForms
  simp

/-- A subdivision into sign pieces remains one under affine transport. -/
theorem Refines.byCuts_map_iff {K L : Complex V} (h : Refines L K)
    (e : V ≃ᵃ[ℝ] W) (H : Finset (V →ᵃ[ℝ] ℝ)) :
    (h.map e).ByCuts (mapForms e H) ↔ h.ByCuts H := by
  have hm (x : V) (A : Set V) : e x ∈ e '' A ↔ x ∈ A := by
    simp [mem_image,e.injective.eq_iff]
  unfold Refines.ByCuts
  rw [(L.mapFace e).surjective.forall]
  refine forall_congr' fun C => ?_
  rw [e.surjective.forall, h.carrier_map e, mapFace_region, mapFace_region]
  refine forall_congr' fun x => ?_
  rw [hm]
  refine forall_congr' fun _ => ?_
  rw [Set.ext_iff, Set.ext_iff (a := C.region), e.surjective.forall]
  simp only [mem_ofPred_eq,hm,sameSigns_map]

end Langlands.Topology.Polyhedral
