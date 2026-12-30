import Langlands.Stabilization.TwistedElliptic.RationalClassCompatibility
import Langlands.Stabilization.TwistedElliptic.RationalAmbientReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicAbelianizationProof
import Langlands.Stabilization.TwistedElliptic.ConnectedEnlargementProof
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof
import Langlands.Stabilization.TwistedElliptic.TranslateLawsProof
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof

/-! # The rational comparison on ambient abelianizations -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Apply the class comparison to a coset and its right translate. -/
theorem rationalAmbientCompatibility : RationalAmbientCompatibilityStatement.{u} := by
  intro F _ _ G hG θ L D q M p w h T R A B φ hφ g z z' hz hz'
  have hq : D.IsSpecialPoint q := by
    obtain ⟨A₀, he, hs, _⟩ := h.2.1
    exact ⟨A₀, he, hs⟩
  obtain ⟨P⟩ := ((connectedEnlargement D q hq).2 M).2 R
  obtain ⟨hD, hspace⟩ := specialSpaceStatement hG D P hq
  obtain ⟨⟨a, _⟩, e, he, _⟩ := hspace p w h.2.2.1 h.1 h.2.1
  let c := e.symm a
  have hab := adelicAbelianization hG θ p h.2.2.1 T
  obtain ⟨y, hy⟩ := (hab.2.1 c).exists
  obtain ⟨c', hc'⟩ := (hab.2.2.2.1 c g).exists
  have hy' := hab.2.2.2.2 c c' g y z hc' hy hz
  have htr : P.RightTranslate D (e c) g (e c') := by
    intro x hx
    exact (he c' _).mpr (Enlargement.Corresponds.rightTranslate D ((he c x).mp hx) hc')
  have hbr := Enlargement.classOf_translate (innerLaws hG D R hq) (translateLaws hG D P hq)
    hD hq transporterClassStatement (e c) (e c') htr hz'
  have cmp := rationalClassCompatibility hG D M p w h T R A B φ hφ P
  have hmul := cmp c' (e c') _ (he c') hy'
  rw [map_mul, map_mul, cmp c (e c) y (he c) hy, hbr] at hmul
  exact mul_left_cancel hmul

end Langlands.Stabilization.TwistedElliptic
