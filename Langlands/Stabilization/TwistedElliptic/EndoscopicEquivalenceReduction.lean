import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceSteps

/-! # Reduction of the comparison of equivalent elliptic endoscopic pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace EllipticEndoscopy

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

/-- An equivalence of elliptic pairs gives an isomorphism of their endoscopic groups compatible
with the torus map, once quasi-split groups are compared by `WeylComparisonStatement`. -/
theorem Carries.compatible (hw : WeylComparisonStatement.{u}) {A B : EllipticEndoscopy L}
    {w : A.I.TorusMap B.I} (h : A.Carries B w) : ∃ e, A.Compatible B w e := by
  obtain ⟨_, ⟨⟨_, ⟨e, he, hp⟩, hd⟩, _⟩, _⟩ := h
  have hp' : ∀ p, p ∈ GeometricRoot.pairs A.H.quasiSplit.isConnectedReductive A.H.i ↔
      (e.inv ≫ p.1, p.2 ≫ e.hom) ∈
        GeometricRoot.pairs B.H.quasiSplit.isConnectedReductive B.H.i := by
    rw [A.H.roots, B.H.roots]
    exact hp
  have hd' : ∀ σ, GeometricRoot.discrepancy w σ ∈
      GeometricRoot.weyl (GeometricRoot.pairs B.H.quasiSplit.isConnectedReductive B.H.i) := by
    rw [B.H.roots]
    exact hd
  obtain ⟨f, y, hf⟩ := hw A.H.quasiSplit B.H.quasiSplit A.H.i B.H.i A.H.maximal B.H.maximal
    w e he hp' hd'
  exact ⟨f, y, hf⟩

end EllipticEndoscopy

theorem endoscopicEquivalenceReduction : EndoscopicEquivalenceReductionStatement.{u} :=
  fun hw hm _ _ _ _ A => ⟨fun _ _ h => h.compatible hw, fun U i hi => hm A U i hi⟩

end Langlands.Stabilization.TwistedElliptic
