import Langlands.TraceFormula.TwistedDiscrete.FixedSpectrum
import Langlands.TraceFormula.TwistedDiscrete.LabelOrthogonality
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! # Trace estimates from the discrete spectrum at finite levels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G

/-- The adelic image of a finite level. -/
def finiteLevel (U : OpenSubgroup Hf) : Subgroup H :=
  U.toSubgroup.map (ofFinite F G).toMonoidHom

omit [LocallyOfFiniteType G.X.hom] in
theorem finiteLevel_compact {U : OpenSubgroup Hf} (hU : IsCompact (U : Set Hf)) :
    IsCompact (finiteLevel U : Set H) := hU.image (ofFinite F G).continuous

/-- A compact open finite level of left invariance, without a factorization
assumption on the adelic test. -/
theorem CompactTest.exists_level (f : CompactTest F G) :
    ∃ U : OpenSubgroup Hf, IsCompact (U : Set Hf) ∧
      ∀ k ∈ finiteLevel U, ∀ g, f.val (k * g) = f.val g := by
  obtain ⟨W, hW, hw⟩ := f.property.2.2
  obtain ⟨U, hU, hu⟩ := (finiteAdelicGroupCompactOpenBasis F G).2.mem_iff.mp
    (hW.mem_nhds W.one_mem)
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  exact hw k (hu hk)

/-- A fixed family of differential directions, with a spectral resolution and
polynomial count for the discrete part at each compact open finite level. -/
structure CountedDiscreteSpectrum (hs : SmoothOfRelativeDimension d G.X.hom)
    (ρ : Representation ℂ H E) where
  n : ℕ
  X : Fin n → smoothModel F d
  level : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
    FixedSpectrum hs X ρ (discretePart ρ) (finiteLevel U)

variable [CompleteSpace E] {ρ : Representation ℂ (AdelicGroupPoints F G) E}
  (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)

/-- A closed sum of arbitrary isotypic parts lies in the discrete part. -/
theorem selectedSpan_le_discretePart {M : Type*} [Group M] {π : Representation ℂ M E}
    (hπ : ∀ g y, ‖π g y‖ = ‖y‖) (S : Set (isotypicParts π hπ)) :
    selectedSpan S ≤ discretePart π := by
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun Z => ?_)
    (Submodule.isClosed_topologicalClosure _)
  obtain ⟨W, -, hw⟩ := Z.val.property
  rw [← hw]
  exact Submodule.topologicalClosure_mono (sSup_le_sSup fun _ hQ =>
    (isIrreducibleInvariantSubspace_boundedAction_iff hπ).mp hQ.1)

variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (B : Datum hG A)
  {labels : Set (Label F G hs)}
  (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
  (V : Finset (Langlands.Global.FinitePlace F))
  (hd : DistinctLabels labels V)
  (hK : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)))
  (hL : ∀ x : AdelicGroupPoints F G, ∀ᶠ p in cofinite, atPlace F G (.inr p) x ∈ L p)

include hd hK hL in
/-- One count for the discrete part at the test level supplies all selections
made with the outside Hecke level. The two levels may differ. -/
theorem CountedDiscreteSpectrum.rows (R : CountedDiscreteSpectrum hs ρ)
    {U : OpenSubgroup Hf} (hU : IsCompact (U : Set Hf)) :
    Nonempty (EllipticRows.{u,v,0,v} hs B ρ
      (fun j : labels => selectedSpan (j.val.parts L V ρ hρ)) (finiteLevel U)) := by
  exact (R.level U hU).exists_ellipticRows hρ B _ (fun j => SelectedTrace.invariant _)
    (fun j => selectedSpan_le_discretePart hρ _) (hd.orthogonal L V hρ hK hL)

open Langlands.Automorphic.GroupSchemeFunctions

variable {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
  {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
    (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
  [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]
  [MeasurableSpace A] [BorelSpace A]
  (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
  (hz : ∀ l x y, P.ρP l (B.lift x) y = y)
  (R₀ : CountedDiscreteSpectrum hs B.action)
  (R₁ : ∀ l, CountedDiscreteSpectrum hs (P.ρP l))

include hd hK hL hθ hz R₀ R₁ in
/-- On every compact test the main and proper trace norms have integrable
majorants summable across labels, and the weighted scalar traces satisfy the
joint bound. -/
theorem trace_estimates_of_countedSpectrum (f : CompactTest F G) :
    TraceNormEstimate (fun (j : labels) p => mainOp j.val L V B f.integrable p) ∧
    (∀ i, TraceNormEstimate (fun (j : labels) p =>
      (piDisc j.val L V B P f.integrable p).proper i)) ∧
    LabelTraceBound labels L V B P f.integrable := by
  obtain ⟨U, hU, hf⟩ := f.exists_level
  obtain ⟨S⟩ := nonempty_slice B
  obtain ⟨Q⟩ := R₀.rows B.norm_action B L V hd hK hL hU
  have R := fun l => (R₁ l).rows (P.norm_ρP l) B L V hd hK hL hU
  have h := finiteLevel_compact hU
  refine ⟨Q.traceNormEstimate B.norm_action B.orbit B.U h f hf S (B.action_lift hθ),
    fun i => ?_, ?_⟩
  · exact (R i.1).some.traceNormEstimate (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
      (P.twistOp i) h f hf S (hz i.1)
  exact labelTraceBound_of_ellipticRows h f hf labels L V P hθ hz Q (fun l => (R l).some)

include hd hK hL hθ hz R₀ R₁ in
/-- Every component is trace class at every frequency, with absolute integrals
summable across the label family. -/
theorem traceable_and_labelTraceBound (f : CompactTest F G) :
    (∀ (j : labels) p, Operators.Traceable j.val L V B P (piDisc j.val L V B P f.integrable p)) ∧
    LabelTraceBound labels L V B P f.integrable := by
  obtain ⟨hm, hp, h⟩ := trace_estimates_of_countedSpectrum B L V hd hK hL P hθ hz R₀ R₁ f
  exact ⟨fun j p => ⟨hm.2.1 j p, fun i => (hp i).2.1 j p⟩, h⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
