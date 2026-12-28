import Langlands.Stabilization.TwistedElliptic.FundamentalPairing
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacterExtension
import Langlands.GroupScheme.Derived.CocenterTorusQuotientData
import Langlands.GroupScheme.Derived.MaximalTorusProductSurjectivityProof
import Langlands.GroupScheme.SubgroupIntersectionKernelComparison
import Langlands.GroupScheme.CentralIsogeny.TorusLift

/-! # Integral extension of rational characters annihilating the coroots -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedCharacters

open GroupScheme AlgebraicFundamentalGroup GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (a : Choice F G)

local notation "K" => AlgebraicClosure F

/-- A character trivial on the preimage torus descends to the cocenter. -/
theorem mem_range_of_sc_zero (χ : rationalCharacters a.torus.toGrp)
    (hχ : characterRestrict (CommGroupScheme.groupHom a.scToTorus) χ = 0) :
    χ ∈ (characterRestrict a.inclusion).range := by
  let d := a.derivedInclusion
  let i := a.inclusion
  have hd := a.isCover.isDerivedSubgroup
  have : Mono i.hom.hom := a.isMaximal.2.1.mono_overHom
  have hz := CoverPreimage.characterRestrict_snd_eq_zero
    (CoverPreimage.isCentralFppfCover_of_isCentralIsogeny
      a.isCover.isSimplyConnectedCover.isCentralIsogeny) d i χ hχ
  obtain ⟨Z,q,_,_,hq,hZ,hs⟩ := cocenterTorusQuotientData
    derivedMaximalTorusProductSurjectivity a.isCover.isConnectedReductive hd
  have hsurj : Surjective (i ≫ q).hom.hom.left := (hs _ i a.isMaximal).1
  have : Flat (i ≫ q).hom.hom.left :=
    a.isMaximal.1.flat_of_surjective_hom hZ (i ≫ q) hsurj
  have : IsAffine a.torus.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ a.isMaximal.1
  have : IsAffine Z.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hZ
  have : QuasiCompact (i ≫ q).hom.hom.left := by infer_instance
  have hk : kernelι (i ≫ q) ≫ χ.toMul = 0 := by
    let f : subgroupIntersection i d ⟶ subgroupIntersection d i :=
      pullback.lift (subgroupIntersectionSnd i d) (subgroupIntersectionFst i d)
        (subgroupIntersection_condition i d).symm
    have hf : f ≫ subgroupIntersectionSnd d i = subgroupIntersectionFst i d :=
      pullback.lift_snd _ _ _
    have hz' : subgroupIntersectionSnd d i ≫ χ.toMul = 0 := congrArg Additive.toMul hz
    rw [← kernelCompositeIntersectionIso_hom_comp i d q hd.1 hq.2.2.2,
      ← hf, Category.assoc, Category.assoc, hz']
    simp
  refine ⟨Additive.ofMul (q ≫ FpqcHomDescent.hom (i ≫ q) χ.toMul hk), ?_⟩
  change Additive.ofMul (i ≫ q ≫ FpqcHomDescent.hom (i ≫ q) χ.toMul hk) = χ
  rw [← Category.assoc, FpqcHomDescent.fac]
  rfl

variable [CharZero F]

theorem sc_zero_of_annihilator (χ : rationalCharacters a.torus.toGrp)
    (hχ : χ ∈ annihilator a.isCover.isConnectedReductive a.inclusion) :
    characterRestrict (CommGroupScheme.groupHom a.scToTorus) χ = 0 := by
  have hG := a.isCover.isConnectedReductive
  have := hG.smooth
  have := hG.isAffineHom
  have hK := connectedReductiveFieldExtensionStatement F K G hG
  let := hK.isAffineHom
  have hmax := (maximalTorusBaseChange F K G a.torus a.inclusion
    a.isMaximal.1 a.isMaximal.2.1).mp a.isMaximal
  obtain ⟨J,hJ,P,hP,-⟩ := rootDatumExistence K _ hK (geometric a.torus)
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1) _ hmax
  have hker : a.corootImage K ≤
      (latticePairing (geometric a.torus) (absolute a.torus χ)).ker := by
    rw [a.corootImage_eq_corootSpan hG hP]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change latticePairing (geometric a.torus) (absolute a.torus χ) (P.coroot j) = 0
    exact hχ (P.root j, P.coroot j) ⟨J,hJ,P,hP,j,rfl⟩
  have hinj : Function.Injective (absolute a.scTorus) :=
    (rationalCharacters.equivCharacterLattice (geometric a.scTorus)).injective.comp
      (rationalCharacters.algebraBaseChange_injective F K _)
  let : (latticePairing (geometric a.scTorus)).IsPerfPair :=
    CocharacterUniformizer.latticePairing_isPerfPair K _
      (isSplitTorus_baseChange_of_isSepClosure a.scTorus a.scPreimage_isTorus)
  apply hinj
  apply (LinearMap.IsPerfPair.bijective_left (latticePairing (geometric a.scTorus))).injective
  rw [map_zero, map_zero, absolute_restrict]
  apply LinearMap.ext
  intro ν
  have h := hker (show a.corootMap K ν ∈ a.corootImage K from ⟨ν,rfl⟩)
  rw [LinearMap.mem_ker, latticePairing_apply] at h
  rw [LinearMap.zero_apply, latticePairing_apply, ← Category.assoc]
  exact h

/-- Every rational character of a maximal torus annihilating the absolute
coroots extends integrally to the group. -/
theorem extends_of_isMaximalTorus (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalTorus i) : Extends hG i := by
  let c : Choice F G := { chosenChoice F G hG with torus := S, inclusion := i, isMaximal := hi }
  exact fun χ hχ => mem_range_of_sc_zero c χ (sc_zero_of_annihilator c χ hχ)

/-- Integral restriction identifies the rational characters of the group
with the absolute coroot annihilator on a maximal torus. -/
def restrictionEquiv (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalTorus i) : rationalCharacters G ≃+ annihilator hG i := by
  let c : Choice F G := { chosenChoice F G hG with torus := S, inclusion := i, isMaximal := hi }
  have hm (χ : rationalCharacters G) : characterRestrict i χ ∈ annihilator hG i :=
    FundamentalPairing.mem_annihilator c _ (FundamentalPairing.pair c χ) rfl
  refine AddEquiv.ofBijective ((characterRestrict i).codRestrict _ hm) ⟨?_,?_⟩
  · have hinj := injective_of_center hG i (by
      rw [← maximalTorusCentralizer _ _ hG _ i hi]
      exact center_le_torusCentralizer _)
    exact fun _ _ h => hinj (congrArg Subtype.val h)
  · intro χ
    obtain ⟨ψ,hψ⟩ := extends_of_isMaximalTorus hG hi χ.property
    exact ⟨ψ,Subtype.ext hψ⟩

theorem restrictionEquiv_apply (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalTorus i) (χ : rationalCharacters G) :
    (restrictionEquiv hG hi χ).val = characterRestrict i χ := rfl

end Langlands.Stabilization.TwistedElliptic.MarkedCharacters
