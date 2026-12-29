import Langlands.Stabilization.TwistedElliptic.WeylLift
import Langlands.Stabilization.TwistedElliptic.WeylLiftCocycle
import Langlands.Stabilization.TwistedElliptic.WeylRegularPoint

/-! # A regular class from individual Weyl lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution WeylLift

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Twist the maximal torus of the lifting group and choose a rational point on the
resulting torus whose image is strongly regular. -/
theorem regularWeylOfLift : RegularWeylOfLiftStatement.{u} := by
  intro h F _ _ L S hS U hU u w hw
  obtain ⟨D,p,hsc,hqs,hgal,hfix,C,i,hi,hpre,hlift⟩ := h S hS
  choose r hr hrw using hw
  choose n hn using fun σ => hlift _ (hr σ)
  obtain ⟨T,hT,f,hf⟩ := twist_of_lifts hS hi hpre hgal hU u n r hn hrw
  have hD := hqs.isConnectedReductive
  have := hD.smooth
  have := hD.isAffineHom
  have hiK := (maximalTorusBaseChange F (AlgebraicClosure F) D C i hi.1 hi.2.1).mp hi
  obtain ⟨t,ht,hcent⟩ := regular_point hD hi hT f
  let z := onPoints i (geomIso (CommGroupScheme.groupIso f) t)
  refine ⟨D,p,hsc,hqs,hgal,hfix,(geometric C).toGrp,_,z,hiK.1,hiK.2.1,hcent,?_,?_⟩
  · intro a ha
    exact (hpre a).mpr (mem_torus hcent ha)
  · intro σ
    refine ⟨n σ,?_,r σ,hn σ,hrw σ⟩
    exact (hf σ t).trans (by rw [ht])

end Langlands.Stabilization.TwistedElliptic
