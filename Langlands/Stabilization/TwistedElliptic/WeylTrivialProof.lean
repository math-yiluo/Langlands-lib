import Langlands.Stabilization.TwistedElliptic.WeylHomotopyClasses
import Langlands.Stabilization.TwistedElliptic.EndoscopicCorrectionProof

/-! # Triviality of endoscopic Weyl transport on degree-zero classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Adelic TorusResolution FixedTate WeylHomotopy

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

/-- The transport induced by any corrected lift of an endoscopic Weyl element
is the identity on the abelianized pre-endoscopic complex in degree zero. -/
theorem weylTrivial : WeylTrivialStatement.{u} := by
  intro F _ _ L I hI w hw l q φ hφ
  obtain ⟨H,k,hc,ht⟩ := WeylCorrection.decompose hI (WeylHomotopy.arrow l.t.hom) l.x w hw
    l.carries l.ambient
  let D (σ : Gal F) : geometric I.T.R.T ⟶ geometric I.P.A :=
    WeylHomotopy.arrow (q.Z σ) - (conjugate σ H - H)
  have hd : IsLocallyConstant D :=
    (q.lcZ.prodMk (WeylCorrection.lc_conjugate I.T.R.maxT.1 I.P.torus H)).comp
      fun p => WeylHomotopy.arrow p.1 - (p.2 - H)
  choose K hK using fun σ => WeylCorrection.factor_v I.T I.P.torus (D σ)
    (kills_fixed l q H k hI hc ht σ)
  have hlc : IsLocallyConstant K := by
    refine IsLocallyConstant.desc K (fun a => geomTorusMap I.T.R.v ≫ a) ?_
      (fun _ _ e => cancel_v hI I.P.torus e)
    change IsLocallyConstant fun σ => geomTorusMap I.T.R.v ≫ K σ
    simp_rw [hK]
    exact hd
  exact trivial_of_split l q φ hI hφ H k ht K hlc hK

end Langlands.Stabilization.TwistedElliptic
