import Langlands.Stabilization.TwistedElliptic.CocompactCovolume
import Langlands.Stabilization.TwistedElliptic.ComponentCompactProof
import Langlands.Stabilization.TwistedElliptic.StripCovolume
import Langlands.Global.AdelicFiniteVolumeProof

/-! # Finite volume on the norm-one subgroup via the identity component -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints QuotientIntegration ComponentCompactProof

universe u
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {I C Q : GroupScheme (Spec (CommRingCat.of F))} {i : C ⟶ I} (π : I ⟶ Q)
  (hk : ∀ x, AdelicGroupPoints.map F I Q π x = 1 ↔ x ∈ adelicImage i)

local notation "N" => normOneSubgroup F I
local notation "j₀" => mapNormOne F C I i
local notation "π₀" => AdelicGroupPoints.map F I Q π

include hk in
/-- Restricting the component projection to norm one gives exactly the
norm-one image of the identity component as kernel. -/
theorem mem_normOneRange_iff (hi : Function.Injective (realCharacterDualMap F C I i))
    (x : N) : x ∈ (j₀).toMonoidHom.range ↔ π₀ x.val = 1 := by
  rw [hk]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    have hy' : y ∈ normOneSubgroup F C := by
      apply (characterLog_eq_zero_iff F C y).mp
      apply hi
      rw [map_zero, ← characterLog_map]
      change AdelicGroupPoints.map F C I i y = x.val at hy
      rw [hy]
      exact (characterLog_eq_zero_iff F I x.val).mpr x.property
    exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩

variable (hc : HasCompactOrbit i)

include hk hc in
/-- The norm-one quotient is compact if there is a strip chart lifting
through the identity component. -/
theorem compactSpace_normOneRange [IsAffine I.X.left] [LocallyOfFiniteType I.X.hom]
    (hi : Function.Injective (realCharacterDualMap F C I i))
    (B : StripChart F I) (hB : ∀ v, B.lift v ∈ adelicImage i) :
    CompactSpace (LeftQuotient (j₀).toMonoidHom.range) := by
  have : CompactSpace (Orbit i) := hc
  have hr (x : AdelicGroupPoints F I) : π₀ (B.normPart x).val = π₀ x := by
    change π₀ ((B.lift (B.coords x))⁻¹ * x) = _
    rw [map_mul, map_inv, (hk _).mpr (hB _), inv_one, one_mul]
  have hrel : ∀ a b : AdelicGroupPoints F I, QuotientGroup.rightRel (adelicImage i) a b →
      QuotientGroup.rightRel (j₀).toMonoidHom.range (B.normPart a) (B.normPart b) := by
    intro a b hab
    rw [QuotientGroup.rightRel_apply, ← hk, map_mul, map_inv] at hab
    rw [QuotientGroup.rightRel_apply, mem_normOneRange_iff π hk hi, Subgroup.coe_mul,
      Subgroup.coe_inv, map_mul, map_inv, hr, hr]
    exact hab
  let q : Orbit i → LeftQuotient (j₀).toMonoidHom.range := Quotient.map' B.normPart hrel
  have hq : Continuous q := B.continuous_normPart.quotient_map' hrel
  have hqs : Function.Surjective q := by
    intro z
    induction z using Quotient.inductionOn with
    | h x =>
      refine ⟨toOrbit i x.val, Quotient.sound (show QuotientGroup.rightRel (j₀).toMonoidHom.range
        (B.normPart x.val) x from ?_)⟩
      rw [QuotientGroup.rightRel_apply, mem_normOneRange_iff π hk hi, Subgroup.coe_mul,
        Subgroup.coe_inv, map_mul, map_inv, hr, mul_inv_cancel]
  exact ⟨hqs.range_eq ▸ isCompact_range hq⟩

include hk hc in
/-- A strip chart with lifts through the identity component and an injective
map on real character duals suffice for finite norm-one covolume. -/
theorem normOneFiniteVolume_of_stripChart [IsAffine I.X.left] [Smooth I.X.hom]
    [IsAffine C.X.left] [Smooth C.X.hom] [ConnectedSpace C.X.left]
    [IsClosedImmersion i.hom.hom.left]
    (hi : Function.Injective (realCharacterDualMap F C I i))
    (B : StripChart F I) (hB : ∀ v, B.lift v ∈ adelicImage i) :
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F I) := by
  have hj : IsClosedEmbedding j₀ := by
    apply IsClosedEmbedding.of_comp (g := (Subtype.val : N → AdelicGroupPoints F I))
      IsEmbedding.subtypeVal
    exact (isClosedEmbedding_map F C I i).comp
      (isClosed_normOneSubgroup F C).isClosedEmbedding_subtypeVal
  have : CompactSpace (LeftQuotient (j₀).toMonoidHom.range) := compactSpace_normOneRange π hk hc hi B hB
  have : (j₀).toMonoidHom.range.Normal := by
    have he : (j₀).toMonoidHom.range = ((π₀).toMonoidHom.comp (N).subtype).ker := by
      ext x
      exact mem_normOneRange_iff π hk hi x
    rw [he]
    infer_instance
  have : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure (rationalNormOneSubgroup F C)
      (isDiscrete_rationalNormOneSubgroup F C)) :=
    normOneRationalQuotientFiniteVolume F C inferInstance inferInstance
  apply LeftCosetSpace.isFiniteMeasure_haarQuotientMeasure_of_cocompact_embedding j₀ hj
    (rationalNormOneSubgroup F C) (isDiscrete_rationalNormOneSubgroup F C)
    (rationalNormOneSubgroup F I) (isDiscrete_rationalNormOneSubgroup F I)
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (mapNormOne_rationalNormOne F C I i x).symm⟩

/-- Specialization to the connected component in a smooth affine group. -/
theorem normOneFiniteVolume_of_identityComponent [IsAffine I.X.left] [Smooth I.X.hom]
    [IsAffineHom I.X.hom]
    (hi : Function.Injective (realCharacterDualMap F (identityComponent I) I (identityComponentι I)))
    (B : StripChart F I) (hB : ∀ v, B.lift v ∈ adelicImage (identityComponentι I)) :
    IsFiniteMeasure (normOneRationalQuotientHaarMeasure F I) := by
  have : IsAffine (identityComponent I).X.left := isAffine_of_isAffineHom (identityComponent I).X.hom
  exact normOneFiniteVolume_of_stripChart (componentQuotient I).projection
    (ComponentCompactProof.map_eq_one_iff I) (ComponentCompactProof.hasCompactOrbit I) hi B hB

end Langlands.Stabilization.TwistedElliptic
