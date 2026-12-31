import Langlands.Stabilization.TwistedElliptic.AdelicTransportSteps
import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerClosedProof
import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerSlice
import Langlands.Stabilization.TwistedElliptic.TraceDensityCalibration

/-! # Chart independence of tube volumes on adelic stabilizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter Metric
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace TraceDensity

section Local

variable {B : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {S : Subgroup B} [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]
  {K : Type u} [NontriviallyNormedField K] {mult n d e : ℕ}
  {M : B → Matrix (Fin n) (Fin n) K} {c : Chart S M d} {a : Chart S M e}

/-- Two charts on the same measured subgroup with the same matrix map
have asymptotic volume ratio given by their trace densities. -/
theorem Chart.tendsto_volume_ratio (m : Measure S) [m.IsHaarMeasure] [SFinite m]
    (hf : ChartField K mult) (h1 : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (hc : c.gram.det ≠ 0) (ha : a.gram.det ≠ 0) :
    Tendsto (fun r => (m (c.param '' ball 0 r)).toReal / (m (a.param '' ball 0 r)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (c.density mult / a.density mult)) := by
  have : ProperSpace K := hf.1
  obtain ⟨L, hL, hL'⟩ := Chart.exists_transition_same hc ha
  obtain rfl := Chart.dimension_eq L
  let : MeasurableSpace (Fin d → K) := borel _
  have : BorelSpace (Fin d → K) := ⟨rfl⟩
  let ν : Measure (Fin d → K) := Measure.addHaar
  have h₁ := hf.control ν (c.hasStrictProduct hc h1 hm)
  have h₂ := hf.control ν (a.hasStrictProduct ha h1 hm)
  obtain ⟨x, hx⟩ := c.exists_volumeLimit_of_control ν m h₁
  obtain ⟨y, hy⟩ := a.exists_volumeLimit_of_control ν m h₂
  change c.Calibrated a mult m m
  apply (Chart.calibrated_iff hx hy).mpr
  rw [hx.change hy h₁ h₂ (hf.2.2 ν) (hf.expansion ν) L hL hL', hL.density]
  exact (mul_div_cancel_left₀ _ hy.1.ne').trans
    (mul_div_cancel_right₀ _ (a.density_pos mult ha).ne').symm

end Local

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
  {S : Subgroup (AdelicGroupPoints F H)} {p : Place F} {n : ℕ}

/-- Passing from a local chart ball to a tube multiplies the two volumes
by the same positive finite mass. -/
theorem BoxMeasures.calibrated {m : Measure S} {dm : ∀ q, Measure (atOnly S q)}
    (b : BoxMeasures m dm) {K : Type v} [NontriviallyNormedField K] {mult : ℕ}
    (hf : ChartField K mult) (M : AdelicGroupPoints F H →* (Matrix (Fin n) (Fin n) K)ˣ)
    (C : Set (outside S {p})) (hC : IsCompact C) (hn : C ∈ 𝓝 1) :
    Calibrated (fun g => (M g).val) mult (atOnly S p) (Subtype.val '' C) (m.map Subtype.val) := by
  have := AdelicGroupPoints.secondCountableTopology F H
  have hs := isClosed_atOnly b.closed p
  have : LocallyCompactSpace (atOnly S p) := hs.locallyCompactSpace
  have : SecondCountableTopology (atOnly S p) :=
    hs.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have := b.slice_haar p
  have := b.away_haar {p}
  have hpos := mass_pos_of_compact_nhds (b.away {p}) hC hn
  have h1 : (M 1).val = 1 := by simp only [map_one, Units.val_one]
  have hm (x y) : (M (x * y)).val = (M x).val * (M y).val := by
    simp only [map_mul, Units.val_mul]
  intro d e a c ha hc
  apply (Chart.tendsto_volume_ratio (c := c) (a := a) (dm p) hf h1 hm hc ha).congr'
  filter_upwards with r
  rw [b.tube C c, b.tube C a, mul_div_mul_left _ _ hpos.ne']

/-- Calibration for any closed adelic subgroup whose membership is tested
place by place. -/
theorem IsPlacewise.calibratedAt {T : ∀ q, Subgroup (PlaceGroupPoints F H q)}
    (h : IsPlacewise S T) (hS : IsClosed (S : Set (AdelicGroupPoints F H)))
    (m : Measure S) [m.IsHaarMeasure] (p : Place F) (ρ : MatrixRepresentation H (Fin n)) :
    ∀ C : Set (away S p), IsCompact C → C ∈ 𝓝 1 →
      CalibratedAt ρ (atOnly S p) (Subtype.val '' C) (m.map Subtype.val) p := by
  obtain ⟨dm, hdm⟩ := exists_slice_haar hS
  obtain ⟨b⟩ := h.boxMeasures hS m dm
  rw [← outside_singleton]
  intro C hC hn
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact b.calibrated (K := w.Completion) (ChartField.infinitePlace w)
      ((ρ.affineMatrix (CommAlgCat.of F w.Completion)).comp
        (AdelicGroupPoints.atInfinitePlace F H w).toMonoidHom) C hC hn
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact b.calibrated (K := FiniteCompletion F v) (ChartField.finitePlace v)
      ((ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))).comp
        (AdelicGroupPoints.atFinitePlace F H v).toMonoidHom) C hC hn

end TraceDensity

/-- Haar volumes of tubes on an adelic stabilizer have the prescribed
asymptotic ratio for every pair of nondegenerate charts. -/
theorem adelicTubeRatio : AdelicTubeRatioStatement.{u} := by
  intro F _ _ I G _ _ i R P x dm hdm p n ρ _
  have := P.reductive.isAffineHom
  have := P.reductive.smooth
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  exact (P.stab_isPlacewise x).calibratedAt (P.isClosed_stab x) dm p ρ

end Langlands.Stabilization.TwistedElliptic
