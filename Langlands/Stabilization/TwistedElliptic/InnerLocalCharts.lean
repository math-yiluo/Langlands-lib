import Langlands.Stabilization.TwistedElliptic.TraceDensityCommon
import Langlands.Stabilization.TwistedElliptic.InnerLocalPreservation
import Langlands.Stabilization.TwistedElliptic.EnlargementInnerProof

/-! # Simultaneous local charts for the two adelic subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]

namespace TraceDensity

/-- The norm on a completion used for the balls in the chart tests. -/
@[instance_reducible] def chartNorm : (p : Place F) → NontriviallyNormedField (placeCompletion F p)
  | .inl w => Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  | .inr v => Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))

/-- Exponent converting the field norm to the local modulus. -/
def chartPower : Place F → ℕ
  | .inl w => w.mult
  | .inr _ => 1

theorem chartField_at (p : Place F) :
    letI := chartNorm p
    ChartField (placeCompletion F p) (chartPower p) := by
  cases p with
  | inl w => exact ChartField.infinitePlace w
  | inr v => exact ChartField.finitePlace v

/-- Evaluate an adelic point in the representation at the chosen place. -/
def chartMatrix {H : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (ρ : MatrixRepresentation H (Fin n)) (p : Place F) (g : AdelicGroupPoints F H) :
    Matrix (Fin n) (Fin n) (placeCompletion F p) :=
  (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
    (AdelicGroupPoints.atPlace F H p g)).val

theorem ratioAt_iff {H J : GroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}
    {ρ : MatrixRepresentation H (Fin n)} {τ : MatrixRepresentation J (Fin n)}
    {U V a} {p : Place F} :
    letI := chartNorm p
    RatioAt S T ρ τ U V a p ↔
      LocalRatio (atOnly S p) (atOnly T p) (chartMatrix ρ p) (chartMatrix τ p) (chartPower p) U V a := by
  cases p <;> rfl

end TraceDensity

namespace Enlargement.Inner

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D} {x : WidePoints P.H}

/-- One choice of parameters and comparison of tangent bases, working
for every matched pair of representations at the given place. -/
def LocalChartsAt (Y : P.Inner D) (x : WidePoints P.H) (p : Place F) : Prop :=
  letI := chartNorm p
  ∃ (A : Type u) (_ : CommRing A) (_ : Algebra (placeCompletion F p) A) (_ : Nontrivial A)
    (d : ℕ) (f : (Fin d → placeCompletion F p) → atOnly (Y.stabilizer x) p)
    (g : (Fin d → placeCompletion F p) → atOnly (adelicImage P.i) p)
    (Q : Matrix (Fin d) (Fin d) A),
    ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
      Y.Matched ρ τ → HasCommonCharts f g Q (chartMatrix ρ p) (chartMatrix τ p)

theorem LocalChartsAt.ratios (hc : ∀ p, Y.LocalChartsAt x p)
    {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
    (h : Y.Matched ρ τ) (p : Place F) :
    ∃ U V a, RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p := by
  let := chartNorm p
  obtain ⟨A, rA, aA, hA, d, f, g, Q, hfg⟩ := hc p
  obtain ⟨U, V, a, hu⟩ := (hfg h).ratio (chartPower p)
  exact ⟨U, V, a, ratioAt_iff.mpr hu⟩

theorem LocalChartsAt.measures {p : Place F} (hc : Y.LocalChartsAt x p) :
    ∃ (m : Measure (atOnly (Y.stabilizer x) p)) (l : Measure (atOnly (adelicImage P.i) p)),
      m.IsHaarMeasure ∧ l.IsHaarMeasure ∧
        ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
          Y.Matched ρ τ → ∀ U V a, RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p →
            Tendsto (fun r => (m (Subtype.val ⁻¹' U r)).toReal /
              (l (Subtype.val ⁻¹' V r)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have := Y.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := P.reductive.smooth
  have := Y.reductive.smooth
  have : IsClosedImmersion P.i.hom.hom.left := P.closedI
  have hs := isClosed_atOnly (innerStabilizerClosed D P Y x) p
  have ht : IsClosed (adelicImage P.i : Set (AdelicGroupPoints F P.H)) :=
    (AdelicGroupPoints.isClosedEmbedding_map F P.I P.H P.i).isClosed_range
  have ht' := isClosed_atOnly ht p
  have := AdelicGroupPoints.secondCountableTopology F P.H
  have := AdelicGroupPoints.secondCountableTopology F Y.B
  have : LocallyCompactSpace (atOnly (Y.stabilizer x) p) := hs.locallyCompactSpace
  have : LocallyCompactSpace (atOnly (adelicImage P.i) p) := ht'.locallyCompactSpace
  have : SecondCountableTopology (atOnly (Y.stabilizer x) p) :=
    hs.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : SecondCountableTopology (atOnly (adelicImage P.i) p) :=
    ht'.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  let := chartNorm p
  obtain ⟨A, rA, aA, hA, d, f, g, Q, hfg⟩ := hc
  obtain ⟨n, ρ, τ, h⟩ := innerMatched D P Y
  obtain ⟨m, l, hm, hl, hml⟩ := (hfg h).measures (chartField_at p)
  exact ⟨m, l, hm, hl, fun h' U V a ha => hml (hfg h') U V a (ratioAt_iff.mp ha)⟩

theorem LocalChartsAt.normalization (hc : ∀ p, Y.LocalChartsAt x p) :
    Nonempty (Y.LocalNormalization x) := by
  choose m l hm hl h using fun p => (hc p).measures
  exact ⟨LocalNormalization.ofCompare m l (ratios hc) (fun hm p => h p hm)⟩

end Enlargement.Inner

/-- For special transport it suffices to construct the common parameters
at every place, give the adelic comparison off finitely many places and
provide the connected Tamagawa normalization. -/
theorem specialTransport_of_localCharts (htam : ConnectedTamagawaStatement.{u})
    (hgeom : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
      (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
      {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
      ∀ (Y : P.Inner D) (x : WidePoints P.H), P.Admissible D x →
        (∀ p, Y.LocalChartsAt x p) ∧
        ∃ s e, Y.OutsideMap x s e) :
    SpecialTransportStatement.{u} := by
  refine innerTransportReduction enlargementInner innerStabilizerClosed htam ?_ ?_
  · intro F _ _ G hG θ L D q M R P hq Y x hx
    obtain ⟨hc, hz⟩ := hgeom hG D P hq Y x hx
    obtain ⟨s, e, he⟩ := hz
    obtain ⟨n, ρ, τ, h⟩ := innerMatched D P Y
    choose U V a hA using Enlargement.Inner.LocalChartsAt.ratios hc h
    exact ⟨⟨n, ρ, τ, s, e, U, V, a, h, he, fun p _ => hA p⟩⟩
  · intro F _ _ G hG θ L D q M R P hq Y x hx m di hm hdi
    obtain ⟨b⟩ := Enlargement.Inner.LocalChartsAt.normalization (hgeom hG D P hq Y x hx).1
    exact b.limits m di

end Langlands.Stabilization.TwistedElliptic
