import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.Global.AdelicTorusCompactCover
import Langlands.Global.AdelicParabolicCompactCover
import Langlands.Global.AdelicIwasawaHeight
import Langlands.Global.AdelicAdjunctionIwasawaMeasure
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex

/-! # The height kernel and principal points of a central torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.CentralTorus

open CentralFibre

variable {F : Type} [Field F] [NumberField F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
private theorem injective_of_index {B : GroupScheme (Spec (CommRingCat.of F))}
    (i : B ⟶ G) (hi : (characterRestrict i).range.FiniteIndex) :
    Function.Injective (realCharacterDualMap F B G i) := by
  intro x y he
  apply AddMonoidHom.ext
  intro ψ
  let n := (characterRestrict i).range.index
  have hn : (n : ℝ) ≠ 0 := characterRestrictionIndex_ne_zero F G B i
  obtain ⟨χ, hχ⟩ := (characterRestrict i).range.nsmul_index_mem ψ
  have h : x (characterRestrict i χ) = y (characterRestrict i χ) :=
    congrArg (fun ℓ : RealCharacterDual F G => ℓ χ) he
  let x' : rationalCharacters B →+ ℝ := x
  let y' : rationalCharacters B →+ ℝ := y
  change x' (characterRestrict i χ) = y' (characterRestrict i χ) at h
  rw [hχ, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ hn h

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]
    (j : T ⟶ G) [IsClosedImmersion j.hom.hom.left] (hT : IsTorus T) (hj : IsCentral j)

omit [NumberField F] in
include hT hj in
/-- Even for a nonsplit central torus the ambient heights detect its entire
real character dual. -/
theorem dual_injective : Function.Injective (realCharacterDualMap F T G j) := by
  let i := canonicalComponent F T
  have hi := isSplitComponent_canonicalComponent F T
  have h : IsCentralSplitTorus (i ≫ j) :=
    ⟨⟨hi.1.1.1, hi.1.1.2.comp (inferInstance : IsClosedImmersion j.hom.hom.left)⟩, hj.comp i⟩
  have hinj := injective_of_index (i ≫ j)
    (CharacterRestrictionFiniteIndex.finiteIndex_range_characterRestrict (i ≫ j) h)
  have hred := hT.isConnectedReductive_of_fieldSplitting
  have := canonical_finiteIndex F T hred
  let e := realCharacterDualRestrictionEquiv F T (canonicalTorus F T).toGrp i
    (canonical_characterRestrict_injective F T centralSplitTorusCharacter hred)
  intro x y he
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  change realCharacterDualMap F T G j (realCharacterDualMap F _ T i a) =
    realCharacterDualMap F T G j (realCharacterDualMap F _ T i b) at he
  rw [realCharacterDualMap_comp_apply, realCharacterDualMap_comp_apply] at he
  exact congrArg e (hinj he)

include hT hj in
theorem normOne_iff (z : AdelicGroupPoints F T) :
    AdelicGroupPoints.map F T G j z ∈ normOneSubgroup F G ↔ z ∈ normOneSubgroup F T := by
  rw [← characterLog_eq_zero_iff, ← characterLog_eq_zero_iff, characterLog_map]
  exact (dual_injective j hT hj).eq_iff' (map_zero _)

/-- The norm-one torus maps into the kernel of the ambient height. -/
def toKernel : normOneSubgroup F T →ₜ* kernel (AdelicGroupPoints.map F T G j).toMonoidHom.range where
  toMonoidHom := (mapNormOne F T G j).toMonoidHom.codRestrict _ fun x => ⟨x.val, rfl⟩
  continuous_toFun := (mapNormOne F T G j).continuous.subtype_mk _

include hT hj in
theorem toKernel_surjective : Function.Surjective (toKernel j) := by
  rintro ⟨x, z, hz⟩
  change AdelicGroupPoints.map F T G j z = x.val at hz
  exact ⟨⟨z, (normOne_iff j hT hj z).mp (hz.symm ▸ x.property)⟩, Subtype.ext (Subtype.ext hz)⟩

variable (A : CentralDatum F G)
    (hZ : A.Z = (AdelicGroupPoints.map F T G j).toMonoidHom.range)

include hT hj hZ in
/-- The central principal quotient is a continuous image of the compact
norm-one principal quotient of the torus. -/
theorem compact_principal : CompactSpace (LeftQuotient A.principal) := by
  have := (hasCompactNormOneRationalCover_of_isTorus F T hT).compactSpace
  unfold CentralDatum.principal
  rw [hZ]
  refine compactSpace_leftQuotient_of_surjective (toKernel j).toMonoidHom
    (toKernel j).continuous (toKernel_surjective j hT hj) (Γ := rationalNormOneSubgroup F T) ?_
  rintro _ ⟨x, ⟨q, rfl⟩, rfl⟩
  exact ⟨_, (mapNormOne_rationalNormOne F T G j q).symm⟩

omit [IsAffineHom G.X.hom] in
/-- The ambient rationality condition pulls back to the ordinary principal
subgroup of the norm-one torus. -/
theorem principal_iff [IsAffine G.X.left] (x : normOneSubgroup F T) :
    mapNormOne F T G j x ∈ rationalNormOneSubgroup F G ↔ x ∈ rationalNormOneSubgroup F T := by
  constructor
  · rintro ⟨q, hq⟩
    have h : AdelicGroupPoints.map F T G j x.val ∈ AdelicGroupPoints.rationalSubgroup F G :=
      ⟨q, congrArg (fun y : normOneSubgroup F G => y.val) hq⟩
    obtain ⟨p, hp⟩ := ParabolicIwasawaMeasure.mem_rationalSubgroup_of_map j x.val h
    exact ⟨p, Subtype.ext hp⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, (mapNormOne_rationalNormOne F T G j q).symm⟩

end Langlands.TraceFormula.Ordinary.CentralTorus
