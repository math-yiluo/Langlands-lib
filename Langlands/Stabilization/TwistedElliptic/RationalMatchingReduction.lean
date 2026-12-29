import Langlands.Stabilization.TwistedElliptic.RationalCommutators
import Langlands.Stabilization.TwistedElliptic.RationalBaseGalois

/-! # Matching from the two commutators -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option maxHeartbeats 800000 in
theorem rationalMatchingReduction : RationalMatchingReductionStatement.{u} := by
  intro h F _ _ G hG θ L D q M p w hd T R A B φ hi P Q
  obtain ⟨N⟩ := A.geometricMaps hd.translatedComparison
  obtain ⟨O, ho, hr⟩ := hd.diagonal_factors P A.k
  let Z := N.tests hG
  have hb := Z.base ho hr
  exact ⟨Z.covers, O, hb, h hG D M p w hd T R A B φ hi P Q N O ho hb, ho.quotient,
    ⟨Z.matching Q P⟩⟩

end Langlands.Stabilization.TwistedElliptic
