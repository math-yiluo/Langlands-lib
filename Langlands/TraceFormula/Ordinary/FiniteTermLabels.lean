import Langlands.TraceFormula.Ordinary.FiniteTerm
import Langlands.TraceFormula.Ordinary.LabelExpansion
import Langlands.TraceFormula.Ordinary.SliceAverage

/-! # The actual label set for an individual ordinary summand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.DiscreteComponent

open CentralFibre TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.SelectedTrace

universe w

attribute [local instance] haar measurable borel prob quotientMeasurable
  CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : DiscreteComponent.{w} F G) (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F)) (t : ℝ) (i : D.data.family.ι)

local notation "H" => normOneSubgroup F G
local notation "T" => D.data.family.term i
local notation "S" => D.data.slices L V t

/-- Sum over the full family's actual labels, for just the index `i`. -/
def termLabels (k : C_c(H, ℂ)) : ℂ :=
  ∑' a, (T).trace ((S).classes a) D.dg k

private def single : TraceFamily.{0,0,0} H where
  «ι» := Unit
  term _ := T
  weight _ := 1

local notation "P" => D.single i

private theorem single_trace (s : Set (UnitaryClass.{0,0} H)) (k : C_c(H, ℂ)) :
    (P).trace s D.dg k = (T).trace s D.dg k := by
  change (∑ _ : Unit, (1 : ℂ) * (T).trace s D.dg k) = _
  rw [Fintype.sum_unique, one_mul]

variable (hp : (D.data.family.term i).FiniteProfiles D.data.induction.hG (D.data.atRadius t) D.A.D)
    (g : D.A.D.normOne)

include hp in
private theorem single_estimated : (P).Estimated (D.data.atRadius t) D.dg g.val :=
  fun _ => hasTranslateEstimate_of_finite _ _ _ _
    (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport)
    ((T).finite_translateSpace D.data.induction.hG (D.data.atRadius t) D.A.D hp g)

include hp in
theorem translated_term_traceClass (z : kernel D.A.Z) (a : D.data.LabelFibre L V t) :
    IsTraceClass ((T).compression ((S).classes a) D.dg (CentralLift.translate z g.val)) :=
  (P).traceClass _ D.dg _ ((P).estimated_translate _ D.dg g.val
    ((P).estimated_mono D.dg g.val (D.single_estimated t i hp g) ((S).subset a))
    D.A.central_kernel z) ()

include hp in
theorem translated_term_hasSum (z : kernel D.A.Z) :
    HasSum (fun a => (T).trace ((S).classes a) D.dg (CentralLift.translate z g.val))
      (D.termLabels L V t i (CentralLift.translate z g.val)) := by
  have h := (P).translated_slices D.dg g.val S (D.single_estimated t i hp g) D.A.central_kernel z
  simp only [D.single_trace] at h
  exact h.summable.hasSum

variable (B : D.A.Level)

/-- Occurrence in a summand suffices even when the total coefficient cancels. -/
theorem term_label_of_invariant (h : B.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (hg : B.LeftInvariantProjection g.val) (π : UnitaryClass.{0,0} H)
    (hπ : π ∈ D.termSupport t i) (hn : π.character D.dg g.val ≠ 0) :
    ∃! a : D.data.LabelFibre L V t, π ∈ (S).classes a := by
  have hf : π.OutsideFixed D.data.induction.hG L V := by
    apply (B.unramified_iff_fixed L V D.data.induction.hG π h).mp
    exact of_not_not fun hr =>
      hn (B.character_zero_of_leftInvariantProjection D.dg D.compatible π hπ.2 g.val hg hr)
  obtain ⟨ν, hν, ht⟩ := hπ.1.1
  obtain ⟨χ, hχ⟩ := π.exists_heckeLabel D.data.induction.hG L V ν hν hf
    (OutsideAlgebra.commutative L V hc)
  have hi : π ∈ Set.range (T).classOf := by_contra fun hn' => hπ.1.2 ((T).coefficient_zero hn')
  let a : D.data.LabelFibre L V t :=
    ⟨heckeLabel D.data.induction.hsmooth V (L.away V) (ν, χ),
      ⟨⟨(ν, χ), rfl⟩, i, π, hi, hχ⟩, ht⟩
  exact ⟨a, hχ, fun _ hj => (S).unique hj (show π ∈ (S).classes a from hχ)⟩

include hp in
theorem termLabels_average (h : B.MatchesOutside L V) (hc : OutsideAlgebra.SphericalOff L V)
    (hg : B.LeftInvariantProjection g.val) :
    Integrable (fun q : LeftQuotient D.A.principal =>
      D.termLabels L V t i (CentralLift.translate q.out g.val) * (D.A.onKernel q.out : ℂ)) D.dq ∧
    CentralProjection.average D.A.principal D.dq D.A.onKernel
      (fun z => D.termLabels L V t i (CentralLift.translate z g.val)) = D.projectTerm t g T := by
  have hav := (P).average_slices D.dg g.val S D.A.principal D.A.onKernel D.dq D.A.central_kernel
    (fun _ => D.trivialOn i) D.right D.A.continuous_onKernel D.automorphic
    (D.single_estimated t i hp g) (fun π hπ hn => by
      have hi : (T).coefficient π ≠ 0 := by
        obtain ⟨_, _, hi⟩ := (P).exists_term hπ.1.2
        exact hi
      exact (D.term_label_of_invariant L V t i g B h hc hg π ⟨⟨hπ.1.1, hi⟩, hπ.2⟩ hn).exists)
  simp only [TraceFamily.projected, D.single_trace] at hav
  exact hav

end Langlands.TraceFormula.Ordinary.DiscreteComponent
