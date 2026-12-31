import Langlands.Stabilization.TwistedElliptic.TraceDensityReference
import Langlands.Stabilization.TwistedElliptic.AdelicTransportGlobal
import Langlands.Stabilization.TwistedElliptic.InnerLocalCharts

/-! # Transport from simultaneous comparison charts at each place -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
  (P : AdelicPair R)

/-- One pair of parameter maps, with a single matrix comparing the tangent
bases over a common algebra, works for every closed matrix embedding. -/
def TransportCharts (x : P.Rep) (p : Place F) : Prop :=
  letI := chartNorm p
  ∃ (E : Type u) (_ : CommRing E) (_ : Algebra (placeCompletion F p) E) (_ : Nontrivial E)
    (d : ℕ) (f : (Fin d → placeCompletion F p) → atOnly (P.stab x) p)
    (g : (Fin d → placeCompletion F p) → atOnly (adelicImage P.a) p)
    (Q : Matrix (Fin d) (Fin d) E),
    ∀ {n : ℕ} {ρ : MatrixRepresentation P.H (Fin n)}, IsClosedSubgroup ρ →
      HasCommonCharts f g Q (chartMatrix ρ p) (chartMatrix ρ p)

private theorem measure_against (x : P.Rep) (p : Place F) (h : P.TransportCharts x p)
    (mRef : Measure (atOnly (adelicImage P.a) p)) (hmRef : mRef.IsHaarMeasure) :
    letI := chartNorm p
    ∃ m : Measure (atOnly (P.stab x) p), m.IsHaarMeasure ∧
      ∀ {n : ℕ} {ρ : MatrixRepresentation P.H (Fin n)}, IsClosedSubgroup ρ →
        Against (chartMatrix ρ p) (chartPower p) m mRef := by
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := P.reductive.smooth
  have := AdelicGroupPoints.secondCountableTopology F P.H
  have hs := isClosed_atOnly (P.isClosed_stab x) p
  have ht := isClosed_atOnly (P.isClosed_stab ⟨1, P.invariant_one⟩) p
  rw [P.stab_one ⟨1, P.invariant_one⟩ rfl] at ht
  have : LocallyCompactSpace (atOnly (P.stab x) p) := hs.locallyCompactSpace
  have : LocallyCompactSpace (atOnly (adelicImage P.a) p) := ht.locallyCompactSpace
  have : SecondCountableTopology (atOnly (P.stab x) p) :=
    hs.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : SecondCountableTopology (atOnly (adelicImage P.a) p) :=
    ht.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  let := chartNorm p
  obtain ⟨E, _, _, _, d, f, g, Q, hQ⟩ := h
  obtain ⟨n, ρ, hρ⟩ := P.exists_closedRepresentation
  obtain ⟨m, hm, hcal⟩ := (hQ hρ).against (chartField_at p) mRef
  exact ⟨m, hm, fun hτ => hcal (hQ hτ)⟩

/-- At each place choose a single reference measure on the ordinary image.
Its cancellation gives the comparison between arbitrary stabilizers. -/
theorem exists_sliceComparison_of_charts (hc : ∀ x p, P.TransportCharts x p) :
    ∃ dm : ∀ (x : P.Rep) p, Measure (atOnly (P.stab x) p),
      (∀ x p, (dm x p).IsHaarMeasure) ∧
      ∀ (x y : P.Rep) {k : ℕ} {ρ : MatrixRepresentation P.H (Fin k)},
        IsClosedSubgroup ρ → ∀ p, SliceComparison (dm x) (dm y) ρ p := by
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := P.reductive.smooth
  have ht := P.isClosed_stab ⟨1, P.invariant_one⟩
  rw [P.stab_one ⟨1, P.invariant_one⟩ rfl] at ht
  obtain ⟨mRef, hmRef⟩ := exists_slice_haar ht
  choose dm hm h using fun (x : P.Rep) (p : Place F) =>
    P.measure_against x p (hc x p) (mRef p) (hmRef p)
  refine ⟨dm, hm, ?_⟩
  intro x y n ρ hρ p
  let := chartNorm p
  have := (chartField_at p).1
  have hv := (h x p hρ).compare (h y p hρ)
  obtain ⟨U, V, a, hr⟩ := hv.ratio
  exact ⟨⟨U, V, a, ratioAt_iff.mpr hr⟩, fun _ _ _ ht => hv.limit (ratioAt_iff.mp ht)⟩

end Langlands.Stabilization.TwistedElliptic.AdelicPair
