import Langlands.Stabilization.TwistedElliptic.QuasiOrder
import Langlands.Stabilization.Elliptic.BorelTorusCosetLift
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.HomImage
import Langlands.GroupScheme.RelativeLevi.AdjointTorusWeilPresentationProof
import Langlands.GroupScheme.RelativeLevi.HenselianBorelReduction
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Torus.FiniteEtaleInduced
import Langlands.GroupScheme.Torus.CentralExtensionSplit
import Langlands.GroupScheme.Torus.RelativeFieldComparison

/-! # The two quotient tori of a Borel torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "X" => Spec (CommRingCat.of F)

/-- A common maximal torus mapping to the cocenter with induced torus kernel
and to an induced torus with kernel the inverse image of the full centre. -/
structure BorelQuotients (c : Cocenter F G) where
  torus : CommGroupScheme X
  inclusion : torus.toGrp ⟶ G
  maximal : IsMaximalTorus inclusion
  intersection : CommGroupScheme X
  i : intersection.toGrp ⟶ torus.toGrp
  extension : IsZExtension i (inclusion ≫ c.quotient)
  adjoint : CommGroupScheme X
  projection : torus.toGrp ⟶ adjoint.toGrp
  induced : IsInducedTorus adjoint
  quotient : RelativeRoot.IsFppfQuotient ((center G).comap inclusion) projection

/-- The full central quotient of a maximal torus in a rational Borel is
induced. Use the relative Borel theorem over the field spectrum. -/
theorem exists_induced_adjoint_quotient (hG : IsConnectedReductive G)
    {B : GroupScheme X} {T : CommGroupScheme X} (b : B ⟶ G)
    (hb : IsGeometricBorelSubgroup b) (i : T.toGrp ⟶ B) (hi : IsMaximalTorus (i ≫ b)) :
    ∃ (P : CommGroupScheme X) (p : T.toGrp ⟶ P.toGrp), IsInducedTorus P ∧
      RelativeRoot.IsFppfQuotient ((center G).comap (i ≫ b)) p := by
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence F G hG
  let hT := hi.1.isConnectedReductive_of_fieldSplitting
  let hA := hq.isAdjoint.isSemisimple.isConnectedReductive
  have := hT.isAffineHom
  have := hT.smooth
  have := hT.connectedSpace
  have := hA.isAffineHom
  have := hA.smooth
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨D, j, f, hj, he, hf, hs, -, hp, -⟩ := HomImage.exists_image ((i ≫ b) ≫ q)
  have hquot : RelativeRoot.IsFppfQuotient ((center G).comap (i ≫ b)) f := by
    refine ⟨hf, hs, hp, ?_⟩
    have := hj.mono_overHom
    ext U x
    rw [mem_range_kernelι_iff, ← hq.kernelCenter.2]
    change x ≫ f.hom.hom = 1 ↔ x ≫ (i ≫ b).hom.hom ∈ (SubgroupFunctor.range (kernelι q)).carrier U
    rw [mem_range_kernelι_iff, Category.assoc, ← Grp.comp_hom_hom, ← he, Grp.comp_hom_hom,
      ← Category.assoc, ← cancel_mono j.hom.hom, MonObj.one_comp]
  obtain ⟨E, _, _, _, _, _, ⟨e⟩⟩ := relativeBorelAdjointTorusWeilPresentation F G B b
    hG.isReductive (hb.isRelativeBorelSubgroup hG) T i hi.1.isRelativeTorus hi.2.1
    hi.isFibrewiseMaximalTorus D f hquot
  exact ⟨WeilGm.commGroupScheme (CommRingCat.of F) E, f ≫ e.hom,
    WeilGm.isInducedTorus_of_formallyEtale F E, hquot.comp_iso e⟩

theorem nonempty_borelQuotients (c : Cocenter F G) (hqs : IsQuasiSplit G)
    (h : HasSimplyConnectedDerivedGroup G) : Nonempty (BorelQuotients c) := by
  let hG := hqs.isConnectedReductive
  obtain ⟨D, d, hd, hsc⟩ := h
  have := hd.1.mono_overHom
  obtain ⟨B, b, hb⟩ := hqs.exists_isGeometricBorelSubgroup
  obtain ⟨T, i, hi⟩ := StarActionQuasiSplit.exists_isMaximalTorus_comp_of_isGeometricBorel hG hb
  obtain ⟨P, p, hP, hp⟩ := exists_induced_adjoint_quotient hG b hb i hi
  have hS := isInducedTorus_derivedIntersection hG d hd hsc b hb i _ rfl hi
  have hs := isMaximalTorus_commutativeSubgroupIntersectionSnd_derived hG d hd _ hi
  exact ⟨⟨T, i ≫ b, hi, commutativeSubgroupIntersection (i ≫ b) d,
    commutativeSubgroupIntersectionFst (i ≫ b) d,
    isZExtension_cocenter_restriction hG c hsc.isSemisimple.isConnectedReductive hd hs hS hi
      (commutativeSubgroupIntersection_condition _ _), P, p, hP, hp⟩⟩

end Langlands.Stabilization.TwistedElliptic
