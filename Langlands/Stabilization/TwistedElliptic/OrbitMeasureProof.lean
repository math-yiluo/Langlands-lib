import Langlands.Stabilization.TwistedElliptic.OrbitMeasureReductionProof
import Langlands.GroupScheme.Lie.FixedAdjointDeterminant
import Langlands.GroupScheme.Cartan.LieInduction

/-! # Measure on adelic twisted orbits

The tangent image of the stable centralizer coincides with the fixed Lie algebra.
Its neutral component therefore has trivial adjoint determinant. Compactness of the
adelic component quotient and the normal subgroup formula then give unimodularity
of the stable centralizer itself.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

open GroupScheme Global Centralizer Endoscopy.SimultaneousTransfer OrbitMeasureReductionProof

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

section Tangent

variable {k : Type u} [Field k]
  {G C I : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] [Smooth C.X.hom]
  [IsAffineHom I.X.hom] [Smooth I.X.hom]

local instance {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom J.X.hom]
    [Smooth J.X.hom] : CommGroup (lieKernel (identityComponent J) k) :=
  lieKernelCommGroup (identityComponent J)

local instance {J : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom J.X.hom]
    [Smooth J.X.hom] : Module k (Additive (lieKernel (identityComponent J) k)) :=
  lieKernelModule (identityComponent J)

/-- Any intermediate subgroup between the identity component of a fixed group
and the full fixed group has the same tangent image. -/
private theorem range_eq_fixed (a : G ≅ G) (j : C ⟶ G)
    (hj : (endomorphismFixedSubgroup a.hom).IsRepresentedBy j)
    (i : I ⟶ G) [Mono i.hom.hom]
    (hl : SubgroupFunctor.range (identityComponentι C ≫ j) ≤ SubgroupFunctor.range i)
    (hu : SubgroupFunctor.range i ≤ endomorphismFixedSubgroup a.hom)
    (x : Additive (lieKernel G k)) :
    x ∈ LinearMap.range (Lie.targetMapLinear (identityComponentι I ≫ i) k) ↔
      Lie.targetMapLinear a.hom k x = x := by
  have hr : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance,rfl⟩
  rw [← hr.lie_eq_range_identityComponent k]
  have h : (SubgroupFunctor.range i).lie k = (endomorphismFixedSubgroup a.hom).lie k := by
    refine le_antisymm (SubgroupFunctor.lie_mono k hu) ?_
    rw [hj.lie_eq_range_identityComponent k]
    rintro _ ⟨y, rfl⟩
    exact hl _ (SubgroupFunctor.mem_range.mpr ⟨y.toMul.val, rfl⟩)
  rw [h, SubgroupFunctor.mem_lie, mem_endomorphismFixedSubgroup]
  constructor
  · intro hx
    exact Additive.toMul.injective (Subtype.ext hx)
  · intro hx
    exact congrArg (fun y : Additive (lieKernel G k) => y.toMul.val) hx

end Tangent

/-- The two adelic orbit spaces have unique compatible measures for all choices of Haar
measures, and the quotient by the identity component is compact. -/
theorem orbitMeasure : OrbitMeasureStatement.{u} := by
  intro F _ _ G hG θ p _
  let := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : LocallyOfFiniteType G.X.hom := by have := hG.smooth; infer_instance
  let I := stable hG θ p
  have : IsAffineHom (identityComponent I).X.hom :=
    IdentityComponent.isAffineHom_identityComponent I
  have hs : Smooth (identityComponent I).X.hom := IdentityComponent.smooth_identityComponent I
  have : ConnectedSpace (identityComponent I).X.left := IdentityComponent.connectedSpace_identityComponent I
  have : IsAffine (identityComponent I).X.left := isAffine_of_isAffineHom (identityComponent I).X.hom
  have : LocallyOfFiniteType (identityComponent I).X.hom := inferInstance
  have hcl : IsClosedImmersion (stableι hG θ p).hom.hom.left := (stableCentralizer hG θ p).1
  have : Mono (stableι hG θ p).hom.hom := Over.mono_of_mono_left _
  have : Mono (identityComponentι I ≫ stableι hG θ p).hom.hom := by
    rw [Grp.comp_hom_hom, IdentityComponent.identityComponentι_hom_hom]
    infer_instance
  have hdet := Lie.adjointDeterminant_eq_zero_of_fixed hG (adjointAt θ p)
    (identityComponentι I ≫ stableι hG θ p)
    (range_eq_fixed _ (full hG θ p).hom (full hG θ p).represents (stableι hG θ p)
      (neutral_le_stable hG θ p) (stable_le_full hG θ p))
  have hI0 := AdelicGroupPoints.modularCharacter_eq_one_of_adjointDeterminant_eq_zero F
    (identityComponent I) (AdelicGroupPoints.modularCharacter_eq_characterNorm_of_local F _ _
      (PlaceGroupPoints.localModularCharacterAdjointDeterminant F _ hs)) hdet
  have hcI := adelicComponentCompact I
  have hI := modularCharacter_eq_one_of_normal (identityComponentι I)
    (AdelicGroupPoints.isClosedEmbedding_map F _ _ _)
    (adelicImage_identityComponentι_normal I) hI0 hcI
  have hGu : ∀ x : AdelicGroupPoints F G, modularCharacter x = 1 :=
    AdelicGroupPoints.modularCharacter_eq_one_of_isConnectedReductive F G hG
  refine ⟨?_, ?_, hcI⟩
  · exact hasOrbitMeasures_of_modularCharacter _ (AdelicGroupPoints.isClosedEmbedding_map F _ _ _) hI hGu
  · exact hasOrbitMeasures_of_modularCharacter _ (AdelicGroupPoints.isClosedEmbedding_map F _ _ _) hI0 hI

end Langlands.Stabilization.TwistedElliptic
