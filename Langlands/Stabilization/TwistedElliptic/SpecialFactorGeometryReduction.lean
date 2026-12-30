import Langlands.Stabilization.TwistedElliptic.SpecialDefectProjection
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof

/-! # From geometric translations to transfer on classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem equations_of_descent {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
    {D : TwistedInnerForm θ L} {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} {P : Enlargement M R} {x : WidePoints P.H}
    (C : P.Factorization D x) (hq : D.IsSpecialPoint q)
    (h : P.Descent D) {a : P.Space D} (hx : Quotient.mk _ x = a.val) :
    ∃ (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp),
      C.StableEquation d ∧ C.AmbientEquation w := by
  have ht := ((h.2.2 a).2 x hx).1
  obtain ⟨c, hc⟩ := (transporterClassStatement D P (P.endpoint D a) x hq ((ht _).mpr rfl)).2
  obtain ⟨d, w, _, _, hd, hw, _⟩ := ((hc C).1 c).mpr rfl
  exact ⟨d, w, hd, hw⟩

theorem specialFactorGeometryReduction : SpecialFactorGeometryReductionStatement.{u} := by
  intro geom F _ _ G hG θ L D X Y y hy A B φ hφ hX hY a b hab
  obtain ⟨x, z, hx, hz, C, C', E, k, p, h, K, hs, ht⟩ :=
    geom hG D X Y y hy A B φ hφ hX hY a b hab
  obtain ⟨d, w, hd, hw⟩ := equations_of_descent C X.special hX hx
  obtain ⟨d', w', hd', hw'⟩ := equations_of_descent C' Y.special hY hz
  refine ⟨x, z, hx, hz, C, C', d, w, d', w', hd, hw, hd', hw', K,
    rfl, C.toral_classes hw, ?_, ?_, h.quotient⟩
  · intro σ τ
    obtain ⟨m, hm, he⟩ := hs σ (C.s τ)
    have hp := h.stable_classes X.special hd hd' σ τ m hm
    rw [he, ← hφ.1] at hp
    exact hp
  · intro σ
    obtain ⟨m, hm, he⟩ := ht σ C.t
    have hp := h.ambient_classes hw hw' σ m hm
    rw [he, ← hφ.2.1, ← mul_assoc] at hp
    exact hp

end Langlands.Stabilization.TwistedElliptic
