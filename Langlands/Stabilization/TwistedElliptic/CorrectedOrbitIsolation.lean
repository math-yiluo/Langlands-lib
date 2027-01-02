import Langlands.Stabilization.TwistedElliptic.EndoscopicInterpolation
import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryDetection

/-! # Isolating rational orbits in source and target charts -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Corrected.Unitary
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

universe u

/-- Only one stable class contributes to the signed source integrals on this
trial. On a central form one can isolate the geometric conjugacy class of
each rational point equipped with orbital data. -/
def CorrectedOrbitIsolationStatement : Prop :=
  (∀ C : Chart, ∃ s : Trial C, s.Detected ∧ s.Signed ∧
    ∀ (p : EllipticPoint C.hG C.θ) (c : Kappa.Space p), Kappa.endpoint p c ∈ s.U →
      StablyConjugate C.hG C.θ 1 p.val) ∧
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) (A : EllipticEndoscopy L)
    (p : A.M.FPoints D) (_ : A.OrbitalData D p),
      ∃ U ∈ 𝓝 (1 : AdelicGroupPoints F A.M.group),
        ∀ (q : A.M.FPoints D) (r : A.OrbitalData D q),
          (¬ ∃ x : Geom A.M.group, x⁻¹ * p.val * x = q.val) → r.Avoids p U

end Langlands.Stabilization.TwistedElliptic
