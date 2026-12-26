import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsGalois

/-! # Labesse II.4.1–2 for admissible tori -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Labesse II.4.1–2: the orbit properties of the roots of an admissible torus and, for every
Galois-fixed character, the two reduced Galois-stable systems with the description of the
pre-endoscopic coroots. -/
theorem endoscopicRoots : EndoscopicRootsStatement.{u} := by
  intro F _ _ L T
  obtain ⟨g⟩ := T.nonempty_geom
  exact ⟨g.orbitProperties, fun κ => ⟨g.endo_reduced κ, g.endo_stable κ, g.pre_reduced κ,
    g.pre_stable κ, g.preCoroots_eq κ⟩⟩

end Langlands.Stabilization.TwistedElliptic
