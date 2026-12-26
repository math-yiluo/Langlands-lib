import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps
import Langlands.GroupScheme.SimplyConnected.HomLift
import Langlands.GroupScheme.Derived.Functoriality

/-! # Lifting homomorphisms to simply connected derived covers -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- A homomorphism of connected reductive groups lifts to the simply connected
covers of their derived groups. -/
theorem derivedCoverLift : DerivedCoverLiftStatement.{u} := by
  intro k _ _ H G DH CH DG CG dH πH dG πG coverH coverG φ
  have hCG := coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have hDG := coverG.isSimplyConnectedCover.isSemisimple.isConnectedReductive
  have : IsAffineHom DG.X.hom := hDG.isAffineHom
  let f : CH ⟶ DG :=
    πH ≫ coverH.isDerivedSubgroup.map coverG.isDerivedSubgroup φ
  refine ⟨SimplyConnectedHomLift.liftHom f πG coverG.isSimplyConnectedCover.isCentralIsogeny
    coverH.isSimplyConnectedCover.isSimplyConnected hCG inferInstance, ?_⟩
  rw [← Category.assoc, SimplyConnectedHomLift.liftHom_comp, Category.assoc,
    IsDerivedSubgroup.map_comp]

end Langlands.Stabilization.TwistedElliptic
