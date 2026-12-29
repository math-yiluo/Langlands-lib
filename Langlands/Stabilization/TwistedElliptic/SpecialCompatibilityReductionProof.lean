import Langlands.Stabilization.TwistedElliptic.SpecialCompatibility
import Langlands.Stabilization.TwistedElliptic.SpecialAmbientTransfer

/-! # Compatibility for inner abelianization and the reduction to related cosets -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem specialAmbient_of_innerLaws (laws : InnerLawsStatement.{u}) :
    SpecialAmbientStatement.{u} := by
  intro F _ _ G hG θ L D X Y y C h g z z' hz hz'
  have H := laws hG D (M := Y.model) Y.R Y.special
  obtain ⟨A⟩ := h.2.1
  obtain ⟨B⟩ := (h.2.2 A).1
  obtain ⟨φ, hφ⟩ := ((h.2.2 A).2 B).1
  obtain ⟨p, hp⟩ := TorusResolution.Alignment.exists_conjugator
    (M := X.model) (N := Y.model) (R := X.R) (S := Y.R) (y := y) H A
  exact (((h.2.2 A).2 B).2 φ hφ _).symm.trans
    (hφ.inner_ab (M := X.model) (N := Y.model) (R := X.R) (S := Y.R) H hp hz hz')

theorem specialCompatibilityReduction : SpecialCompatibilityReductionStatement.{u} := by
  refine ⟨specialAmbient_of_innerLaws, ?_⟩
  intro ambient related F _ _ G hG θ L D X Y y C h
  exact ⟨ambient hG D X Y y C h, related hG D X Y y C h⟩

end Langlands.Stabilization.TwistedElliptic
