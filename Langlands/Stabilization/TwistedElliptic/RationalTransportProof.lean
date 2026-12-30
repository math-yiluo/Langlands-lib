import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.RationalQuasiSemisimple
import Langlands.Stabilization.TwistedElliptic.RationalElliptic
import Langlands.Stabilization.TwistedElliptic.InnerCanonicalProof
import Langlands.Stabilization.TwistedElliptic.RationalAmbientCompatibility

/-! # Canonical comparison for a rational prenorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisH1

universe u

set_option maxHeartbeats 800000 in
theorem rationalTransport : RationalTransportStatement.{u} := by
  intro F _ _ G hG θ L D q M p w htr hpair
  obtain ⟨A, rfl, hA, ha⟩ := hpair
  have hq := RationalQuasiSemisimple.rationalQuasiSemisimple D p w A htr
  have hi := (specialInner hG θ L D p A hA ⟨w, htr, ha⟩).2 w htr ha
  have hd : RationalPrenormData hG D A.point p w := ⟨htr, ⟨A, rfl, hA, ha⟩, hq, hi⟩
  refine ⟨hq, rationalElliptic hG D M p w hd, fun T R => ?_⟩
  obtain ⟨e, he, hgeom⟩ := hd.innerComparison
  obtain ⟨C, hC⟩ := innerCanonical hG M e he T R
  rw [hgeom] at hC
  obtain ⟨U⟩ := hC.1
  obtain ⟨B⟩ := (hC.2 U).1
  obtain ⟨φ, hφ⟩ := ((hC.2 U).2 B).1
  have hφC := ((hC.2 U).2 B).2 φ hφ
  refine ⟨C, hC, fun P => ⟨?_, ?_⟩⟩
  · intro g z z' hz hz'
    rw [← hφC]
    exact rationalAmbientCompatibility hG D M p w hd T R U B φ hφ g z z' hz hz'
  · intro c a z hc hz
    rw [← hφC]
    exact rationalClassCompatibility hG D M p w hd T R U B φ hφ P c a z hc hz

end Langlands.Stabilization.TwistedElliptic
