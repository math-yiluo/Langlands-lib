import Langlands.TraceFormula.Ordinary.MeasuredGLTwo
import Langlands.Global.EisensteinConstantTerm.UnfoldingIdentification
import Langlands.GroupScheme.RelativeLevi.LeviCoverDescent
import Langlands.GroupScheme.Examples.QuasiSplitUnitarySplitTorus

/-! # Identifying the measured Levi from its rational image -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.MeasuredGLTwo

open TwistedDiscrete TwistedDiscrete.ProperLevi

section Comparison

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    (X : InducingParabolic D M) (Y : InducingParabolic D N)
    (h : parabolicLeviRationalImage F X.p X.l = parabolicLeviRationalImage F Y.p Y.l)

include h in
theorem levi_range_eq :
    SubgroupFunctor.range (X.l ≫ X.p) = SubgroupFunctor.range (Y.l ≫ Y.p) := by
  have hM := X.r.isCompatible.levi.isConnectedReductive
  have hN := Y.r.isCompatible.levi.isConnectedReductive
  apply range_eq_of_carrier_eq
    (X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup)
    (Y.r.isCompatible.levi.isClosedSubgroup.comp Y.r.isCompatible.parabolic.isClosedSubgroup)
    hM.smooth hM.connectedSpace hN.smooth hN.connectedSpace
  apply Subgroup.map_injective (principalPoint_injective F G)
  rw [← rationalImage_eq_map_range, ← rationalImage_eq_map_range]
  exact h

/-- Isomorphism between two inducing Levi groups with equal principal images. -/
def leviIso : M ≅ N :=
  RelativeLevi.subgroupIsoOfRangeEq _ _
    (X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup)
    (Y.r.isCompatible.levi.isClosedSubgroup.comp Y.r.isCompatible.parabolic.isClosedSubgroup)
    (levi_range_eq X Y h)

theorem leviIso_hom_comp :
    (leviIso X Y h).hom ≫ Y.l ≫ Y.p = X.l ≫ X.p :=
  RelativeLevi.subgroupIsoOfRangeEq_hom_comp _ _ _ _ _

end Comparison

private theorem injective_weight :
    Function.Injective (GeneralLinear.blockShapeWeight GLTwo.blocks) := by
  intro x y h
  apply GLTwo.blocks.indexEquiv.symm.injective
  obtain ⟨⟨i, a⟩, rfl⟩ := GLTwo.blocks.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := GLTwo.blocks.indexEquiv.surjective y
  simp only [GeneralLinear.blockShapeWeight, Equiv.symm_apply_apply, neg_inj,
    Int.ofNat_inj, Fin.val_inj] at h
  subst j
  have hsize : GLTwo.blocks.size i = 1 := by fin_cases i <;> rfl
  have : Subsingleton (Fin (GLTwo.blocks.size i)) := by rw [hsize]; infer_instance
  rw [Subsingleton.elim a b]

/-- The two singleton blocks of the standard Borel form a split torus. -/
def diagonalIso : GLTwo.M ≅ splitTorus (Spec (CommRingCat.of ℚ)) (ULift.{0} (Fin 2)) :=
  (GeneralLinear.diagonalTorusIso _ injective_weight (CommRingCat.of ℚ)).symm

variable (hF : GLTwoFamilyStatement.{0})
    {n : ℕ} (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The actual inducing group in the ordinary family, in split coordinates. -/
def torusIso : (parabolics hF e).M () ≅
    splitTorus (Spec (CommRingCat.of ℚ)) (ULift.{0} (Fin 2)) :=
  leviIso ((parabolics hF e).P ()) (borels hF).X (diagonal hF e) ≪≫ diagonalIso

theorem isSplitTorus : IsSplitTorus ((parabolics hF e).M ()) :=
  ⟨ULift.{0} (Fin 2), inferInstance, ⟨torusIso hF e⟩⟩

end Langlands.TraceFormula.Ordinary.MeasuredGLTwo
