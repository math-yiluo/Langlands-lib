import Langlands.Stabilization.TwistedElliptic.EndoscopicAutomorphism

/-! # Geometric hypotheses for the endoscopic stabilizer criterion -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false

/-- Each generator of `A.Aut` is induced on the marking, up to geometric conjugacy,
by an automorphism of the endoscopic group over the base field. -/
def EllipticEndoscopy.RealizesSelfEquivalences {F : Type u} [Field F] [NumberField F]
    {L : QuasiSplitChart F} (A : EllipticEndoscopy L) : Prop :=
  ∀ w : MulAut A.I.T.Target, A.Carries A w → ∃ e, A.Compatible A w e

/-- The geometric stabilizer criterion, separating the hypotheses needed for each clause. -/
def EndoscopicAutomorphismGeometryStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L)
    (A : EllipticEndoscopy L),
    Equivalence (fun p q : A.M.FPoints D => A.Stable p.val q.val) ∧
    (A.RealizesSelfEquivalences →
      A.inner.Normal ∧
      (∀ (c : A.I.T.Target) (u : A.Aut), u ∈ A.autAt c ↔ A.Fixes c u) ∧
      (A.I.Weyl ≤ A.Aut → ∀ c : A.I.T.Target, A.I.T.Rational D c →
        ∀ (B : EllipticEndoscopy L) (w : A.I.TorusMap B.I), A.Carries B w → A.Classifies B w c))

/-- Apply the geometric criterion when both inputs hold for every elliptic pair. -/
theorem EndoscopicAutomorphismGeometryStatement.toAutomorphism
    (h : EndoscopicAutomorphismGeometryStatement.{u})
    (ha : ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
      (A : EllipticEndoscopy L), A.RealizesSelfEquivalences ∧ A.I.Weyl ≤ A.Aut) :
    EndoscopicAutomorphismStatement.{u} := by
  intro F _ _ L G θ D A
  obtain ⟨hs, hi⟩ := ha A
  obtain ⟨he, hk⟩ := h D A
  obtain ⟨_, hf, hc⟩ := hk hs
  exact ⟨he, fun c hr => ⟨hf c, hc hi c hr⟩⟩

end Langlands.Stabilization.TwistedElliptic
