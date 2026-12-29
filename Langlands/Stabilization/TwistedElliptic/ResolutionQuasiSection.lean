import Langlands.Stabilization.TwistedElliptic.AmbientClassInputs
import Langlands.Stabilization.TwistedElliptic.AmbientBounds
import Langlands.Stabilization.TwistedElliptic.ClassLevels
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Langlands.GroupScheme.Torus.MultiplicativeTypeAbsoluteEquivalenceProof
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.GroupScheme.Torus.FiniteGaloisCharacterDescent
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.Absolute.CocharacterAveraging

/-! # Inverting the resolution map up to a positive power -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Split

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F L)

/-- Dualize the equivariant map of cocharacter lattices and descend the resulting
character pullback to a homomorphism over the ground field. -/
private theorem descend_retraction (r : S ⟶ T)
    (hs : IsSplitTorus ((B).obj S).toGrp) (ht : IsSplitTorus ((B).obj T).toGrp)
    (n : ℕ) (p : cocharacterLattice ((B).obj T) →+ cocharacterLattice ((B).obj S))
    (hp : ∀ x : cocharacterLattice ((B).obj S), p (x ≫ (B).map r) = n • x)
    (he : ∀ σ y, p (cocharacterLattice.galoisRepresentation F L T σ y) =
      cocharacterLattice.galoisRepresentation F L S σ (p y)) :
    ∃ g : T ⟶ S, r ≫ g = n • 𝟙 S := by
  have : (latticePairing ((B).obj T)).IsPerfPair := ht.isPerfPair_latticePairing
  let q : characterLattice ((B).obj S) →ₗ[ℤ] characterLattice ((B).obj T) :=
    (latticePairing ((B).obj T)).toPerfPair.symm.toLinearMap.comp
      (p.toIntLinearMap.dualMap.comp (latticePairing ((B).obj S)))
  have hq (χ : characterLattice ((B).obj S)) (y : cocharacterLattice ((B).obj T)) :
      latticePairing ((B).obj T) (q χ) y = latticePairing ((B).obj S) χ (p y) := by
    exact LinearMap.congr_fun ((latticePairing ((B).obj T)).toPerfPair.apply_symm_apply
      (p.toIntLinearMap.dualMap (latticePairing ((B).obj S) χ))) y
  have hσ (σ : L ≃ₐ[F] L) (χ : characterLattice ((B).obj S)) :
      q (characterLattice.galoisRepresentation F L S σ χ) =
        characterLattice.galoisRepresentation F L T σ (q χ) := by
    apply ht.isPerfPair_latticePairing.bijective_left.injective
    apply LinearMap.ext
    intro y
    obtain ⟨y, rfl⟩ := (Representation.apply_bijective
      (cocharacterLattice.galoisRepresentation F L T) σ).2 y
    rw [hq, he, latticePairing_galoisRepresentation, latticePairing_galoisRepresentation, hq]
  obtain ⟨g, hg, -⟩ := hs.existsUnique_hom_of_equivariant_characterMap (T := T) q.toAddMonoidHom hσ
  refine ⟨g, MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective L ?_⟩
  apply hs.hom_ext_characters
  intro χ
  rw [Functor.map_comp, Category.assoc, hg, Functor.map_nsmul, CategoryTheory.Functor.map_id,
    Preadditive.nsmul_comp, Category.id_comp]
  apply hs.isPerfPair_latticePairing.bijective_left.injective
  apply LinearMap.ext
  intro x
  change latticePairing ((B).obj S) ((B).map r ≫ q χ) x = latticePairing ((B).obj S) (n • χ) x
  have h : latticePairing ((B).obj S) ((B).map r ≫ q χ) x =
      latticePairing ((B).obj T) (q χ) (x ≫ (B).map r) := by
    rw [latticePairing_apply, latticePairing_apply, Category.assoc]
  rw [h, hq, hp, map_nsmul, map_nsmul, LinearMap.smul_apply]

/-- A finite map of tori admits a retraction up to a positive multiple. -/
private theorem retract_finite (r : S ⟶ T)
    [IsFinite (CommGroupScheme.groupHom r).hom.hom.left]
    (hs : IsSplitTorus ((B).obj S).toGrp) (ht : IsSplitTorus ((B).obj T).toGrp) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : T ⟶ S, r ≫ g = n • 𝟙 S := by
  have : IsFinite (CommGroupScheme.groupHom ((B).map r)).hom.hom.left :=
    MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap F L) (CommGroupScheme.groupHom r)).flip
      (inferInstanceAs (IsFinite (CommGroupScheme.groupHom r).hom.hom.left))
  obtain ⟨hf, hfg⟩ := ht.free_finite_cocharacterLattice
  obtain ⟨n, p, hn, hp, he⟩ := AmbientBounds.exists_retraction
    (cocharacterLattice.galoisRepresentation F L S) (cocharacterLattice.galoisRepresentation F L T)
    (RealTorusSpace.cocharacterMapInt ((B).map r)).toAddMonoidHom
    (cocharacterMapInt_injective_of_isFinite ((B).map r))
    (fun σ x => (cocharacterLattice.galoisRepresentation_postcompose F L r σ x).symm)
  exact ⟨n, hn, descend_retraction L r hs ht n p hp he⟩

end Split

/-- Finiteness of the simply connected covering, followed by the derived subgroup
inclusion, gives a finite restriction to the maximal tori of a resolution. -/
theorem resolutionQuasiSection : ResolutionQuasiSectionStatement.{u} := by
  intro F _ _ I G _ _ i R
  let r : R.Tsc ⟶ R.T := Additive.ofMul R.r
  have : IsFinite R.πG.hom.hom.left := R.coverG.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion R.dG.hom.hom.left := R.coverG.isDerivedSubgroup.1
  have : IsFinite (R.πG ≫ R.dG).hom.hom.left := by
    change IsFinite (R.πG.hom.hom.left ≫ R.dG.hom.hom.left)
    infer_instance
  have : IsFinite (CommGroupScheme.groupHom r).hom.hom.left :=
    isFinite_torusRestriction R.maxTsc.2.1 R.maxT.2.1 (R.πG ≫ R.dG) r R.r_spec.symm
  obtain ⟨L₁, h₁⟩ := exists_finiteGalois_isSplitTorus R.Tsc R.maxTsc.1
  obtain ⟨L₂, h₂⟩ := exists_finiteGalois_isSplitTorus R.T R.maxT.1
  let L := L₁ ⊔ L₂
  obtain ⟨n, hn, g, hg⟩ := retract_finite L r (h₁ L le_sup_left) (h₂ L le_sup_right)
  refine ⟨n, hn, CommGroupScheme.groupHom g, ?_⟩
  change (CommGroupScheme.groupHom (r ≫ g)).hom.hom = _
  rw [hg, ← natCast_zsmul]
  have h := comp_groupHom_zsmul (𝟙 R.Tsc.toGrp.X) (n : ℤ) (𝟙 R.Tsc)
  rw [Category.id_comp, Category.id_comp, zpow_natCast] at h
  exact h

end Langlands.Stabilization.TwistedElliptic
