import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacterInputs
import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacterTopology

/-! # Topology and comparison of endoscopic characters from adelic inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

/-- A continuous open homomorphism tests closedness of subgroups, even when its
image is a proper open subgroup. -/
theorem isClosed_subgroup_of_preimage {X G : Type*} [Group X] [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : X →* G) (hf : Continuous f) (ho : IsOpenMap f) (H : Subgroup G)
    (hc : IsClosed (f ⁻¹' (H : Set G))) : IsClosed (H : Set G) := by
  apply isClosed_of_closure_subset
  intro x hx
  have hU : IsOpen ((fun t => x * f t) '' Set.univ) :=
    ((isOpenMap_mul_left x).comp ho) _ isOpen_univ
  obtain ⟨_, ⟨t, _, rfl⟩, ht⟩ :=
    mem_closure_iff.mp hx _ hU ⟨1, Set.mem_univ _, by simp⟩
  have hft : t ∈ f ⁻¹' closure (H : Set G) :=
    (H.topologicalClosure.mul_mem_cancel_left hx).mp (subset_closure ht)
  rw [ho.preimage_closure_eq_closure_preimage hf, hc.closure_eq] at hft
  exact (H.mul_mem_cancel_right hft).mp ht

namespace TorusResolution

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G}

/-- Closedness and compactness descend from the adelic representative conditions. -/
theorem AmbientImageControlled.closed_compact {R : TorusResolution i} (h : R.AmbientImageControlled) :
    IsClosed (R.ambientToClasses.range : Set R.ClassH0) ∧ CompactSpace R.E := by
  obtain ⟨hc, s, K, hs, hK, hrep⟩ := h
  refine ⟨isClosed_subgroup_of_preimage R.tori.classEdge R.tori.continuous_classEdge
    R.tori.isOpenMap_classEdge _ hc, ?_⟩
  let q := QuotientGroup.mk' R.ambientToClasses.range
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk _).continuous
  let p : R.ClassH0 × Points R.tori.C 𝔸[F] → R.E :=
    fun a => q (a.1 * R.tori.classEdge a.2)
  have hp : Continuous p :=
    hq.comp (continuous_fst.mul (R.tori.continuous_classEdge.comp continuous_snd))
  have he : p '' (s ×ˢ K) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R.ambientToClasses.range a
    obtain ⟨y, hy, t, ht, z, rfl⟩ := hrep x
    refine ⟨(y, t), ⟨hy, ht⟩, ?_⟩
    have hz : q (R.ambientToClasses z) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩
    change q (y * R.tori.classEdge t) = q (y * R.tori.classEdge t * R.ambientToClasses z)
    rw [map_mul q _ (R.ambientToClasses z), hz]
    exact (mul_one (q (y * R.tori.classEdge t))).symm
  exact ⟨he ▸ (hs.isCompact.prod hK).image hp⟩

open scoped CategoryTheory.MonObj in
/-- On adelic points of the maximal torus, the ambient edge gives an abelianization
with trivial factor in the simply connected cover. -/
theorem hasAmbientAb_ambientEdge (R : TorusResolution i) (t : Points R.T 𝔸[F]) :
    R.HasAmbientAb (GroupScheme.affinePointsTarget R.T.toGrp R.t (CommAlgCat.of F 𝔸[F]) t)
      (R.ambientEdge t) := by
  refine ⟨1, extend R.T.toGrp t, 1, ?_, ?_, ?_⟩
  · rw [map_one, one_mul]
    simp only [extend, wideMap, Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]
  · intro σ
    simp
  · have cycle (D : CoeffComplex (Gal F)) (z : D.C) (hz : ∀ σ, D.γ σ z = z) :
        (1, 1, z) ∈ D.cycles := by
      refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩ <;> simp [hz]
    exact ⟨cycle R.ambient _ (fun σ => action_extend R.T.toGrp σ t), rfl⟩

namespace ComparisonSystem

variable (D : ComparisonSystem i) (R S : TorusResolution i)

/-- The relative adelic comparison is continuous by the adelic edge test. -/
theorem continuous_adelic : Continuous (D.adelic R S) :=
  CoinducedGroupTopology.continuous_of_continuous_comp R.tori.adelicEdge rfl _
    (D.continuous_adelic_edge R S)

/-- The ambient comparison is continuous by the ambient edge test. -/
theorem continuous_ambient : Continuous (D.ambient R S) :=
  CoinducedGroupTopology.continuous_of_continuous_comp R.ambientEdge rfl _
    (D.continuous_ambient_edge R S)

/-- After comparison the ambient edge still abelianizes the same adelic group element. -/
theorem hasAmbientAb_edge (t : Points R.T 𝔸[F]) :
    S.HasAmbientAb (GroupScheme.affinePointsTarget R.T.toGrp R.t (CommAlgCat.of F 𝔸[F]) t)
      (D.ambient R S (R.ambientEdge t)) :=
  D.hasAmbientAb R S _ _ (R.hasAmbientAb_ambientEdge t)

/-- Transporting an edge class lifted from the maximal torus commutes with the map
from ambient adelic cohomology. -/
theorem adelic_ambientEdge (t : Points R.T 𝔸[F]) :
    D.adelic R S (R.tori.adelicEdge
      (GroupScheme.affinePointsTarget R.T.toGrp R.v (CommAlgCat.of F 𝔸[F]) t)) =
      S.fromAmbient.onH0 (D.ambient R S (R.ambientEdge t)) := by
  rw [← D.fromAmbient]
  congr 1

/-- The class edge comparison is determined by projection from the adelic edge. -/
theorem classes_classEdge (t : Points R.tori.C 𝔸[F]) :
    D.classes R S (R.tori.classEdge t) =
      S.tori.projection.onH0 (D.adelic R S (R.tori.adelicEdge t)) :=
  D.projection R S (R.tori.adelicEdge t)

/-- Continuity of the class comparison follows by testing on the class edge. -/
theorem continuous_classes : Continuous (D.classes R S) := by
  apply CoinducedGroupTopology.continuous_of_continuous_comp R.tori.classEdge rfl
  exact (S.tori.continuous_projection_onH0.comp (D.continuous_adelic_edge R S)).congr
    fun t => (D.classes_classEdge R S t).symm

/-- The ambient comparison square commutes after projection. -/
theorem ambientToClasses (x : R.AmbientH0) :
    D.classes R S (R.ambientToClasses x) = S.ambientToClasses (D.ambient R S x) := by
  change D.classes R S (R.tori.projection.onH0 (R.fromAmbient.onH0 x)) = _
  rw [D.projection, D.fromAmbient]
  rfl

/-- In particular the comparison transports classes coming from the ambient torus. -/
theorem classes_ambientEdge (t : Points R.T 𝔸[F]) :
    D.classes R S (R.tori.classEdge
      (GroupScheme.affinePointsTarget R.T.toGrp R.v (CommAlgCat.of F 𝔸[F]) t)) =
      S.ambientToClasses (D.ambient R S (R.ambientEdge t)) := by
  rw [← R.ambientToClasses_ambientEdge, D.ambientToClasses]

include D in
/-- Functorial comparison in the opposite direction gives the inverse maps. -/
theorem comparable : R.Comparable S := by
  let a : R.AdelicH0 ≃ₜ* S.AdelicH0 :=
    { toFun := D.adelic R S
      invFun := D.adelic S R
      left_inv := fun x => (D.adelic_comp R S R x).trans (D.adelic_id R x)
      right_inv := fun x => (D.adelic_comp S R S x).trans (D.adelic_id S x)
      map_mul' := (D.adelic R S).map_mul
      continuous_toFun := D.continuous_adelic R S
      continuous_invFun := D.continuous_adelic S R }
  let c : R.ClassH0 ≃ₜ* S.ClassH0 :=
    { toFun := D.classes R S
      invFun := D.classes S R
      left_inv := fun x => (D.classes_comp R S R x).trans (D.classes_id R x)
      right_inv := fun x => (D.classes_comp S R S x).trans (D.classes_id S x)
      map_mul' := (D.classes R S).map_mul
      continuous_toFun := D.continuous_classes R S
      continuous_invFun := D.continuous_classes S R }
  refine ⟨a, c, D.projection R S, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact ⟨D.ambient R S z, (D.ambientToClasses R S z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨D.ambient S R z, ?_⟩
    rw [← D.ambientToClasses, hz]
    exact c.symm_apply_apply x

end ComparisonSystem
end TorusResolution

/-- Topology, duality and independence of resolution from the three adelic inputs. -/
theorem endoscopicCharacterReduction : EndoscopicCharacterReductionStatement.{u} := by
  intro hK hI hD F _ _ G hG θ p hp R
  obtain ⟨hA, hC⟩ := hK hG θ p hp R
  obtain ⟨hR, hE⟩ := (hI hG θ p hp R).closed_compact
  obtain ⟨D⟩ := hD hG θ p hp
  exact ⟨R.characterProperties_of hC hA hR hE, fun S => D.comparable R S⟩

end Langlands.Stabilization.TwistedElliptic
