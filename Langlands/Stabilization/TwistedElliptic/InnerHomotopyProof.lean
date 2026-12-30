import Langlands.Stabilization.TwistedElliptic.InnerComparison
import Langlands.Stabilization.TwistedElliptic.InnerHomotopyPoints
import Langlands.Stabilization.TwistedElliptic.GeometricHomotopy
import Langlands.Stabilization.TwistedElliptic.StableNormalizerCorrection

/-! # Homotopy independence of corrected alignments -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

namespace TorusResolution.Alignment

variable {F : Type u} [Field F] [NumberField F]
  {G I : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {T : TorusResolution i} {R : TorusResolution M.i} {e : overClosure G ≅ overClosure L.group}
  (A A' : T.Alignment R (geomIso e))

/-- The relative conjugator of two alignments normalizes the target torus.
Pull its correction back along the first alignment. -/
theorem toralShift_nonempty : Nonempty (ToralShift A A') := by
  let k := onPoints M.i (A'.k * A.k⁻¹)
  have hk : k ∈ L.I q := by
    rw [← M.range_onPoints]
    exact ⟨_, rfl⟩
  have he (x : Geom T.T.toGrp) : onPoints R.t (geomIso A'.t x) =
      k * onPoints R.t (geomIso A.t x) * k⁻¹ := by
    dsimp only [k]
    rw [A'.ambient, A.ambient, map_mul, map_inv]
    group
  have hn (y : Geom R.T.toGrp) : ∃ z, onPoints R.t z = k * onPoints R.t y * k⁻¹ := by
    obtain ⟨x, rfl⟩ := (geomIso A.t).surjective y
    exact ⟨_, he x⟩
  obtain ⟨Z, K, hc, h⟩ := stableNormalizerCorrection R k hk hn
  refine ⟨⟨A.t.hom ≫ Z, A.c.hom ≫ K, ?_, ?_⟩⟩
  · intro x hx hz
    rw [WeylPoints.atGeom_comp', ← WeylPoints.geomIso_eq_atGeom]
    exact hc _ (by rw [A.quotient, hx, map_one]) ((A.central_iff x).mpr hz)
  · intro x
    have hh := h (geomIso A.t x)
    rw [← he, A.quotient] at hh
    rw [WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', mul_comm]
    have : Mono R.t.hom.hom := R.maxT.2.1.mono_overHom
    apply StableIndexCount.onPoints_injective R.t
    change onPoints R.t (geomIso A'.t x) = onPoints R.t
      (onPoints R.r (onPoints R.f (atGeom Z (geomIso A.t x)) *
        atGeom K (geomIso A.c (onPoints T.v x))) * geomIso A.t x)
    rw [map_mul, ← hh, mul_assoc, inv_mul_cancel, mul_one]

/-- For any two corrections the same toral shift gives a geometric
homotopy, with the last component obtained by descent. -/
theorem geometricHomotopy_nonempty (B : A.Correction) (B' : A'.Correction) :
    Nonempty (GeometricHomotopy B B') := by
  obtain ⟨P⟩ := A.toralShift_nonempty A'
  obtain ⟨l, hloc, hl⟩ := P.existsFactors B B'
  exact ⟨⟨P.H, P.K, l, hloc, P.changeA, P.changeB, P.changeC,
    P.changeU B B' hl, P.changeV B B' hl, P.changeW B B' hl⟩⟩

end TorusResolution.Alignment

/-- The transport attached to an inner comparison is independent up to
homotopy of both the alignment and its correction. -/
theorem innerHomotopy : InnerHomotopyStatement.{u} := by
  intro F _ _ G I _ _ _ i L q M e _ T R A A' B B' φ φ' h h'
  obtain ⟨D⟩ := A.geometricHomotopy_nonempty A' B B'
  exact D.onClasses h h'

end Langlands.Stabilization.TwistedElliptic
