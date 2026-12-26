import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFaithful

/-! # Proof of the Weyl group comparisons for the quotient torus -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option autoImplicit false

namespace EndoscopicTorus

variable {F : Type u} [Field F] {L : QuasiSplitChart F} (T : EndoscopicTorus L)

/-- Finiteness of the ambient Weyl group of the quotient torus and faithfulness modulo the
torus. -/
theorem weylProperties (hT : T.Geometric) (hO : T.OrbitProperties) : T.WeylProperties :=
  ⟨T.weyl_finite hT, carries_refl_iff hT hO⟩

/-- The reflections, the inclusion in the ambient Weyl group and the normalizer description in
every realization. -/
theorem comparison (hO : T.OrbitProperties) (κ : T.DualPoint) : T.Comparison κ :=
  ⟨T.exists_reflects hO κ, endoWeyl_le_weyl hO κ, fun H r => Realization.mem_endoWeyl_iff H r⟩

end EndoscopicTorus

/-- The Weyl group comparisons of Labesse II.1 and II.4. -/
theorem endoscopicWeyl : EndoscopicWeylStatement.{u} := by
  intro F _ _ L T hT hO
  exact ⟨T.weylProperties hT hO, fun κ _ => T.comparison hO κ⟩

end Langlands.Stabilization.TwistedElliptic
