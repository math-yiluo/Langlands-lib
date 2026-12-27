import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureInputs
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts

/-! # The Tamagawa measure on the adelic homogeneous space from its inputs -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- Proof of the reduction: existence and the regularity and invariance properties are
proved in one enlargement by gluing the orbit charts, uniqueness in one enlargement
follows from the uniqueness of the connected Tamagawa and transported measures, and the
independence input passes between enlargements. -/
theorem homogeneousMeasureReduction : HomogeneousMeasureReductionStatement.{u} := by
  intro hres hcos htrans htam hcount hind F _ _ G hG θ p hqs
  have hex : ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R),
      ∃ dx : CosetMeasure (stableι hG θ p), P.Measures dx := by
    intro R P
    have hcomp : P.Comparison := ((hcos hG θ p hqs).2 R).2 P
    obtain ⟨hclosed, m, hm, -⟩ := htrans hG θ p hqs R P
    obtain ⟨-, -, -, dh, hdh, -⟩ := htam P.reductive
    obtain ⟨S, hS, hcov⟩ := hcount hG θ p hqs R P
    refine P.exists_measures hcomp ⟨S, hS, fun c => ?_⟩ hclosed hdh hm
    obtain ⟨e, he⟩ := hcomp
    obtain ⟨x, hx, g, hd⟩ := hcov (e c)
    exact ⟨x, hx, g, (he c _).1 hd⟩
  have huniq : ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R)
      (dx dx' : CosetMeasure (stableι hG θ p)), P.Measures dx → P.Measures dx' → dx = dx' := by
    intro R P dx dx' h h'
    obtain ⟨hclosed, m, -, hmu⟩ := htrans hG θ p hqs R P
    obtain ⟨-, -, -, dh, -, hdhu⟩ := htam P.reductive
    exact P.measures_unique hclosed (fun a b ha hb => (hdhu a ha).trans (hdhu b hb).symm)
      (fun a b ha hb => (hmu a ha).trans (hmu b hb).symm) h h'
  obtain ⟨⟨R, -⟩, -⟩ := hres hG θ p hqs
  obtain ⟨⟨P⟩, -⟩ := (hcos hG θ p hqs).2 R
  obtain ⟨dx, hdx⟩ := hex R P
  refine ⟨⟨dx, ⟨R, P, hdx⟩, ?_⟩, ?_⟩
  · rintro dx' ⟨R', P', hdx'⟩
    exact huniq R P dx' dx (hind hG θ p hqs R' P' R P dx' hdx') hdx
  · rintro dx' ⟨R', P', hdx'⟩
    obtain ⟨hclosed, -⟩ := htrans hG θ p hqs R' P'
    obtain ⟨hreg, hinv⟩ := P'.regular_invariant_of_measures hclosed hdx'
    exact ⟨hreg, hinv, fun R'' P'' => hind hG θ p hqs R' P' R'' P'' dx' hdx'⟩

end Langlands.Stabilization.TwistedElliptic
