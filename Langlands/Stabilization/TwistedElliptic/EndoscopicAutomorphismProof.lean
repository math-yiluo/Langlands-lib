import Langlands.Stabilization.TwistedElliptic.EndoscopicAutomorphismGeometryProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicCorrectionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicInduced
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.LiftProof
import Langlands.Stabilization.TwistedElliptic.WeylComparisonProof
import Langlands.Stabilization.TwistedElliptic.WeylTrivialProof

/-! # The stabilizer criterion for rational endoscopic points -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open PreIndex in
theorem endoscopicAutomorphism : EndoscopicAutomorphismStatement.{u} := by
  apply endoscopicAutomorphismGeometry.toAutomorphism
  intro F _ _ L A
  refine ⟨fun _ h => h.compatible weylComparison, ?_⟩
  intro w hw
  have hr : A.I.Related A.I w := by
    have h := A.I.T.comparison A.orbits A.I.κ
    refine ⟨h.2.1 hw, matchesRoots_of_mem_weyl (I := A.I) A.good.2.2.2.1 hw, fun σ => ?_⟩
    change w * (A.I.T.gal σ * w⁻¹ * (A.I.T.gal σ)⁻¹) ∈ A.I.Weyl
    exact mul_mem hw (A.I.T.endoWeyl_stable A.I.κ h A.H σ (inv_mem hw))
  have hC : A.I.Transports A.I w (.refl _) :=
    ⟨hr, geometricLift A.I A.I A.good A.good w hr, fun X =>
      ⟨correction A.I A.I A.good A.good w hr X, fun Y =>
        ⟨induced A.I A.I A.good A.good w hr X Y, fun φ hφ =>
          weylTrivial A.I A.good w hw X Y φ hφ⟩⟩⟩
  exact Subgroup.subset_closure (show A.Carries A w from ⟨_, hC, fun _ => rfl⟩)

end Langlands.Stabilization.TwistedElliptic
