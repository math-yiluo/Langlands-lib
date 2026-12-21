import Langlands.Stabilization.Spectral.SliceSeparation

/-! # Separating the normalized discrete term by Fourier inversion -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u

private theorem estimate_one {J : Type*} {X : Type u} [MeasureSpace X] {E : J → Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℂ (E j)]
    [∀ j, CompleteSpace (E j)] {T : ∀ j, X → E j →L[ℂ] E j} (hT : TraceNormEstimate T)
    (j : J) {s : Set (E j)} (b : HilbertBasis s ℂ (E j)) :
    ∃ g : X → ℝ, Integrable g ∧ ∀ᵐ p, traceNormIn b (T j p) ≤ g p := by
  obtain ⟨_, _, g, hg, _, hle⟩ := hT
  exact ⟨g j, hg j, (hle j).mono fun p hp => hp s b⟩

private theorem canonical_separable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 (canonicalMeasure F G)) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F G) := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology (CanonicalQuotient F G) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (LeftCosetSpace.isOpenQuotientMap_mk (canonicalRationalSubgroup F G)).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- At height zero the normalized coefficient is the selected slice trace plus
  the integral of the selected proper remainder over the height frequencies. -/
theorem sliceSeparation : SliceSeparationStatement := by
  classical
  intro ht hn F _ _ G _ _ d hsmooth hG A _ _ _ _ _ labels s L V B κ _ levi _
    HP _ _ _ _ HQ _ _ _ P S hθ hΓ hz J f hf hr hm hp
  refine ⟨fun t => ⟨((hm t).absolute hn).1 s, fun i => ((hp t i).absolute hn).1 s⟩, ?_⟩
  let := canonical_separable hG
  let W := s.val.parts L V B.action B.norm_action
  let Q : ProperTerms S.measure B.θ B.ω B.a (AdelicGroupPoints.rationalSubgroup F G)
      levi HP HQ :=
    { selected s.val L V B P with
      measurable := fun l => aestronglyMeasurable_boundedAction S.measure (P.norm_ρP l)
        (S.orbit (P.aestronglyMeasurable l) (hz l)) }
  let test := fun t => B.splitTest (f t)
  have htest := fun t => S.integrable_splitTest (hf t)
  have hFh := fun t => (hr t).1
  have h0 := fun t => (hr t).2
  have hμ := S.orbit B.orbit (B.action_lift hθ)
  obtain ⟨r, b, _⟩ := exists_hilbertBasis ℂ (mainSpace s.val L V B)
  have : Countable r := countable_of_hilbertBasis b
  choose rP bP _ using fun l => exists_hilbertBasis ℂ (selectedSpan (Q.selected l))
  have : ∀ l, Countable (rP l) := fun l => countable_of_hilbertBasis (bP l)
  have em (t : J) (p : A) : mainOp s.val L V B (hf t) p =
      summandCompression (selectedSpan W)
        (heightTwistedOperator S.measure B.norm_action hμ (htest t) p ∘L
          B.U.toContinuousLinearEquiv.toContinuousLinearMap) := by
    unfold mainOp Datum.integrated
    rw [S.integrated_eq B.orbit (B.action_lift hθ) B.norm_action (hf t)]
    rfl
  have ep (t : J) (i : Σ l, RegularClass (levi l)) (p : A) :
      (piDisc s.val L V B P (hf t) p).proper i = Q.compressionAt i (htest t) p := by
    change summandCompression (selectedSpan (Q.selected i.1))
      (integratedOperator Measure.haar (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
        (B.test (f t) p) (B.integrable_test (hf t) p) ∘L
        (Q.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap) = _
    rw [S.integrated_eq (P.aestronglyMeasurable i.1) (hz i.1) (P.norm_ρP i.1) (hf t)]
    rfl
  have hmain (t : J) : FourierInput S.measure B.norm_action hμ (htest t) (hFh t)
      (h0 t) (selectedSpan W) B.U.toContinuousLinearEquiv.toContinuousLinearMap b := by
    apply ht hn
    · intro p
      have hc := (hm t).2.1 s p
      simp only [em] at hc
      exact hc
    · have hb := estimate_one (hm t) s b
      simp_rw [em] at hb
      exact hb
  have hproper (t : J) (i : Σ l, RegularClass (levi l)) :
      FourierInput S.measure (Q.norm_ρP i.1) (Q.aestronglyMeasurable i.1) (htest t)
        (hFh t) (h0 t) (selectedSpan (Q.selected i.1))
        (Q.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap (bP i.1) := by
    apply ht hn
    · intro p
      change IsTraceClass (Q.compressionAt i (htest t) p)
      rw [← ep]
      exact (hp t i).2.1 s p
    · have hb := estimate_one (hp t i) s (bP i.1)
      simp_rw [ep] at hb
      exact hb
  -- For the top contribution only the zero relative height quotient enters.
  let LG : LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ :=
    { MF := AdelicGroupPoints.rationalSubgroup F G
      le_GF := le_rfl
      UP := ⊥
      dim := 0
      aG := ⊤
      act := fun _ => 1
      act_aG := fun _ _ _ => Submodule.mem_top
      act_mul := fun _ _ _ => rfl }
  obtain ⟨⟨q⟩, hsub⟩ := LG.regularClass_top rfl rfl hΓ
  let : Fintype (RegularClass LG) := Fintype.ofSubsingleton q
  have hsep := discreteTermSeparation_fourier LG rfl rfl hΓ B.norm_action hμ B.U W Q
    test htest hFh h0 b hmain bP hproper
  intro t
  have he (p : A) : (selected s.val L V B P).remainder (B.test (f t))
      (B.integrable_test (hf t)) p = Q.remainderAt (htest t) p := by
    unfold ProperTerms.remainder ProperTerms.remainderAt
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (congrArg operatorTrace (ep t i p))
  have hdisc (p : A) : Operators.trace s.val L V B P (piDisc s.val L V B P (hf t) p) =
      expansionAt LG B.norm_action hμ B.U W Q (htest t) p := by
    rw [trace_piDisc, em, he, expansionAt, Fintype.sum_subsingleton _ q,
      LG.coefficient_of_top rfl rfl, Complex.ofReal_one, one_mul]
    rfl
  have hR := Q.integral_remainderAt test htest hFh h0 bP t (hproper t)
  simp only [coefficient_zero, hdisc, he, hR.2]
  exact hsep t

end Langlands.Stabilization.Spectral
