import Langlands.Stabilization.TwistedElliptic.SpecialFactorTransfer
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof

/-! # From matched special factorizations to equality of classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Evaluate a coset class on arbitrary solutions of the two defect equations. -/
theorem Enlargement.Factorization.classOf_defects
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {x : WidePoints P.H} (C : P.Factorization D x) (hq : D.IsSpecialPoint q)
    (h : P.Descent D) {a : P.Space D} (hx : Quotient.mk _ x = a.val)
    {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} {w : Gal F → WidePoints R.Tsc.toGrp}
    (hd : C.StableEquation d) (hw : C.AmbientEquation w) :
    ∃ hc : C.triple d w ∈ R.tori.classes.cycles,
      R.tori.classes.classOf ⟨C.triple d w, hc⟩ = P.classOf D a := by
  obtain ⟨ht, C₀, h₀⟩ := (h.2.2 a).2 x hx
  obtain ⟨z, hz⟩ := (transporterClassStatement D P (P.endpoint D a) x hq ((ht _).mpr rfl)).2
  obtain ⟨hd', hw', hc⟩ := (hz C).2 d w hd hw
  refine ⟨hc, Eq.trans ?_ (((hz C₀).1 _).mp h₀).symm⟩
  exact ((hz C).1 _).mp ⟨d, w, hd', hw', hd, hw, hc, rfl⟩

theorem specialRelatedReduction : SpecialRelatedReductionStatement.{u} := by
  intro space transfer F _ _ G hG θ L D X Y y E h a b hab
  have hX := (space hG D X.P X.special).1
  have hY := (space hG D Y.P Y.special).1
  obtain ⟨A⟩ := h.2.1
  obtain ⟨B⟩ := (h.2.2 A).1
  obtain ⟨φ, hφ⟩ := ((h.2.2 A).2 B).1
  obtain ⟨x, z, hx, hz, C, C', d, w, d', w', hd, hw, hd', hw', K, hm⟩ :=
    transfer hG D X Y y h.1 A B φ hφ hX hY a b hab
  obtain ⟨hc, he⟩ := C.classOf_defects X.special hX hx hd hw
  obtain ⟨hc', he'⟩ := C'.classOf_defects Y.special hY hz hd' hw'
  rw [← he, ← he', ← ((h.2.2 A).2 B).2 φ hφ]
  exact hm.onH0 hc hc'

end Langlands.Stabilization.TwistedElliptic
