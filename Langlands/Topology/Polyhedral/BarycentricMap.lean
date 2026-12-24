import Langlands.Topology.Polyhedral.AffineEquiv
import Langlands.Topology.Polyhedral.Barycentric

/-! # Affine naturality of barycentric triangulation -/

noncomputable section
open Set
open scoped Classical
namespace Langlands.Topology.Polyhedral

variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace Complex

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem map_mean (e : V ≃ᵃ[ℝ] W) (s : Finset V) (hs : s.Nonempty) :
    e ((s.card : ℝ)⁻¹ • ∑ x ∈ s, x) =
      ((s.image e).card : ℝ)⁻¹ • ∑ y ∈ s.image e, y := by
  have ha (v : V) : e v = e.linear v + e 0 := by
    simpa only [vadd_eq_add,add_zero] using e.map_vadd 0 v
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [Finset.card_image_of_injective _ e.injective, Finset.sum_image e.injective.injOn]
  have sum_eq : ∑ x ∈ s, e x = ∑ x ∈ s, (e.linear x + e 0) :=
    Finset.sum_congr rfl fun x _ => ha x
  rw [sum_eq, Finset.sum_add_distrib, Finset.sum_const, ha, map_smul, map_sum,
    smul_add, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]

theorem map_barycentre (K : Complex V) (e : V ≃ᵃ[ℝ] W) (F : K.Face) :
    e (barycentre F.val) = barycentre (K.mapFace e F).val := by
  have hn : F.vertices_finite.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := F.compact.extremePoints_nonempty F.nonempty
    exact ⟨x, by simpa using hx⟩
  rw [barycentre, barycentre, mapFace_val, vertices_image, dite_eq_left F.vertices_finite,
    dite_eq_left (F.vertices_finite.image e), Set.Finite.toFinset_image e F.vertices_finite]
  exact map_mean e _ hn

/-- The direct image of a hull with vertices indexed by old faces. -/
theorem map_hull (K : Complex V) (e : V ≃ᵃ[ℝ] W) (b : K.Face → V)
    (b' : (K.map e).Face → W) (h : ∀ F, e (b F) = b' (K.mapFace e F)) (s : Set K.Face) :
    e '' convexHull ℝ (b '' s) = convexHull ℝ (b' '' (K.mapFace e '' s)) := by
  rw [show e '' convexHull ℝ (b '' s) = convexHull ℝ (e '' (b '' s)) from
    e.toAffineMap.image_convexHull _, image_image, image_image]
  simp_rw [h]

/-- Transport of derived subdivisions with corresponding interior points. -/
theorem map_derived (K : Complex V) (e : V ≃ᵃ[ℝ] W) (b : K.Face → V)
    (hb : ∀ F, b F ∈ F.region) (b' : (K.map e).Face → W) (hb' : ∀ F, b' F ∈ F.region)
    (h : ∀ F, e (b F) = b' (K.mapFace e F)) :
    (K.derived b hb).map e = (K.map e).derived b' hb' := by
  apply Complex.ext
  ext A
  constructor
  · rintro ⟨_,⟨σ,hn,hσ,rfl⟩,rfl⟩
    refine ⟨σ.image (K.mapFace e), hn.image _, ?_, ?_⟩
    · rw [Finset.coe_image]
      exact IsChain.image_iso_iff.mpr hσ
    · rw [Finset.coe_image]
      exact K.map_hull e b b' h _
  · rintro ⟨τ,hn,hτ,rfl⟩
    let σ := τ.image (K.mapFace e).symm
    have hs : IsChain (· ≤ ·) (σ : Set K.Face) := by
      unfold σ
      rw [Finset.coe_image]
      exact IsChain.image_iso_iff.mpr hτ
    refine ⟨_,⟨σ,hn.image _,hs,rfl⟩,?_⟩
    rw [K.map_hull e b b' h]
    simp [σ,image_image]

/-- The actual closed complexes agree after affine transport. -/
theorem map_barycentric (K : Complex V) (e : V ≃ᵃ[ℝ] W) :
    K.barycentric.map e = (K.map e).barycentric :=
  K.map_derived e _ (fun F => F.barycentre_mem) _ (fun F => F.barycentre_mem) (K.map_barycentre e)

/-- Identify transported faces with the faces of a complex presented by an equality. -/
def mapFaceOfEq {K : Complex V} {L : Complex W} (e : V ≃ᵃ[ℝ] W) (he : K.map e = L) :
    K.Face ≃o L.Face := he ▸ K.mapFace e

@[simp] theorem mapFaceOfEq_val {K : Complex V} {L : Complex W} (e : V ≃ᵃ[ℝ] W)
    (he : K.map e = L) (F : K.Face) : (mapFaceOfEq e he F).val = e '' F.val := by
  subst L
  rfl

end Complex

open Langlands.Topology.Polyhedral.Complex

theorem Refines.carrier_mapFaceOfEq {K L : Complex V} {M : Complex W} (h : Refines L K)
    (e : V ≃ᵃ[ℝ] W) (he : L.map e = M) (g : Refines M (K.map e)) (C : L.Face) :
    g.carrier (mapFaceOfEq e he C) = K.mapFace e (h.carrier C) := by
  subst M
  exact h.carrier_map e C

namespace Complex
variable (K : Complex V) (e : V ≃ᵃ[ℝ] W)

/-- The affine action on barycentric simplices with target the subdivision of the image. -/
def mapBarycentricFace : K.barycentric.Face ≃o (K.map e).barycentric.Face :=
  mapFaceOfEq e (K.map_barycentric e)

@[simp] theorem mapBarycentricFace_val (C : K.barycentric.Face) :
    (K.mapBarycentricFace e C).val = e '' C.val := mapFaceOfEq_val _ _ _

@[simp] theorem mapBarycentricFace_region (C : K.barycentric.Face) :
    (K.mapBarycentricFace e C).region = e '' C.region := by
  rw [Face.region, mapBarycentricFace_val, e.intrinsicInterior_image]
  rfl

@[simp] theorem mapBarycentricFace_dim (C : K.barycentric.Face) :
    (K.mapBarycentricFace e C).dim = C.dim := by
  rw [Face.dim, mapBarycentricFace_val]
  exact K.barycentric.mapFace_dim e C

theorem mapBarycentricFace_carrier (C : K.barycentric.Face) :
    (K.map e).barycentric_refines.carrier (K.mapBarycentricFace e C) =
    K.mapFace e (K.barycentric_refines.carrier C) :=
  K.barycentric_refines.carrier_mapFaceOfEq e (K.map_barycentric e) _ C

end Complex
end Langlands.Topology.Polyhedral
