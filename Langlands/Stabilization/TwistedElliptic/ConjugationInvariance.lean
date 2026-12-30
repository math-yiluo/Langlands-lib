import Langlands.Stabilization.TwistedElliptic.RationalConjugation
import Langlands.Stabilization.TwistedElliptic.AmbientClassComparison

/-! # Rational twisted conjugacy invariance of the elliptic summand -/

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

/-- Each of the three factors attached to a rational elliptic class is independent
of its representative. -/
theorem conjugationInvariance : ConjugationInvarianceStatement.{u} := by
  intro F _ _ G hG θ M p q h
  obtain ⟨x, -, hx⟩ := h
  change x⁻¹ * p.val * rationalPoints.map θ.hom x = q.val at hx
  let := hG.isAffineHom
  obtain ⟨c, hc⟩ := RationalConjugation.stableIso hG hx
  have hd : @Measure.map _ _
      (AdelicGroupPoints.measurableSpace F (stable hG θ q.val))
      (AdelicGroupPoints.measurableSpace F (stable hG θ p.val))
      (adelicPointsIso F c) (M.di q) = M.di p := by
    refine CovolumeIso.quasi_map c (M.centralizer q).choose_spec.1
      (M.centralizer p).choose_spec.1 (orbitMeasure hG θ p.val p.property.1).2.1 ?_
    intro a b ha hb
    refine CovolumeIso.connected_map (IdentityComponent.mapIso c) ha hb ?_
    intro hI hJ
    let := hI.smooth
    let := hI.isAffineHom
    let := hJ.smooth
    let := hJ.isAffineHom
    intro R S
    exact R.ambientClass_card_of_iso S (IdentityComponent.mapIso c)
  refine ⟨M.tau_eq p ?_, RationalConjugation.index hG hx,
    RationalConjugation.orbital M c hc hd hx⟩
  let : IsAffine (stable hG θ q.val).X.left :=
    isAffine_of_isAffineHom (stable hG θ q.val).X.hom
  let : IsAffine (stable hG θ p.val).X.left :=
    isAffine_of_isAffineHom (stable hG θ p.val).X.hom
  have ht := CovolumeIso.covolume c (M.centralizer q).choose_spec.2
  rw [hd] at ht
  exact ht

end Langlands.Stabilization.TwistedElliptic
