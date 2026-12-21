import Langlands.TraceFormula.Ordinary.Multiplicity
import Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder

/-! # Character expansion on an arbitrary selection of isotypic parts -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi

universe u v

/-- A strongly continuous unitary action and a unitary in its commutant. -/
structure TraceTerm (H : Type u) [Group H] [TopologicalSpace H] where
  E : Type v
  [normed : NormedAddCommGroup E]
  [innerSpace : InnerProductSpace ℂ E]
  [complete : CompleteSpace E]
  ρ : Representation ℂ H E
  isometry : ∀ g x, ‖ρ g x‖ = ‖x‖
  continuous : ∀ x, Continuous (fun g => ρ g x)
  U : E ≃ₗᵢ[ℂ] E
  commute : ∀ g x, ρ g (U x) = U (ρ g x)

attribute [instance] TraceTerm.normed TraceTerm.innerSpace TraceTerm.complete

namespace TraceTerm

variable {H : Type u} [Group H] [TopologicalSpace H] (D : TraceTerm.{u,v} H)

abbrev Part := isotypicParts D.ρ D.isometry

theorem exists_pointed (i : D.Part) :
    ∃ P : PointedIrreducible D.ρ, isotypicPart D.ρ D.isometry P.space = i.val := by
  obtain ⟨W, hW, hi⟩ := i.property
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW.2.1
  obtain ⟨x, hx⟩ := exists_ne (0 : W)
  exact ⟨⟨W, hW, (‖x‖⁻¹ : ℂ) • x, norm_smul_inv_norm hx⟩, hi⟩

/-- Use a single irreducible copy within each isotypic part. -/
def model (i : D.Part) : UnitaryModel.{u,v} H where
  E := D.E
  ρ := D.ρ
  isometry := D.isometry
  continuous := D.continuous
  P := (D.exists_pointed i).choose

theorem part_model (i : D.Part) :
    isotypicPart D.ρ D.isometry (D.model i).P.space = i.val :=
  (D.exists_pointed i).choose_spec

def classOf (i : D.Part) : UnitaryClass.{u,v} H := UnitaryClass.ofModel (D.model i)

theorem classOf_injective : Function.Injective D.classOf := by
  intro i j he
  obtain ⟨e, he⟩ := (UnitaryClass.ofModel_eq_iff (D.model i) (D.model j)).mp he
  apply Subtype.ext
  rw [← D.part_model i, ← D.part_model j]
  symm
  apply (isotypicPart_eq_iff D.isometry (D.model j).P.irreducible
    (D.model i).P.irreducible).mpr
  exact ⟨(isIrreducibleInvariantSubspace_boundedAction_iff D.isometry).mpr
    (D.model i).P.irreducible, e, fun g x => congrArg Subtype.val (he g x)⟩

theorem pairwise : Pairwise fun i j : D.Part => i.val.IsOrtho j.val := by
  intro i j hij
  rw [← D.part_model i, ← D.part_model j]
  apply (isotypicDecomposition D.ρ D.isometry).2.1 _ _
    (D.model i).P.irreducible (D.model j).P.irreducible |>.2
  rw [D.part_model i, D.part_model j]
  exact fun h => hij (Subtype.ext h)

/-- Multiplicity trace of the irreducible class in this term, extended by zero. -/
def coefficient : UnitaryClass.{u,v} H → ℂ :=
  Function.extend D.classOf (fun i => (D.model i).multiplicityTrace D.U D.commute) 0

@[simp] theorem coefficient_classOf (i : D.Part) :
    D.coefficient (D.classOf i) = (D.model i).multiplicityTrace D.U D.commute :=
  D.classOf_injective.extend_apply _ _ i

theorem coefficient_zero {π : UnitaryClass.{u,v} H} (hπ : π ∉ Set.range D.classOf) :
    D.coefficient π = 0 := Function.extend_apply' _ _ _ hπ

variable (s : Set (UnitaryClass.{u,v} H))

/-- Select precisely the isotypic parts whose class belongs to `s`. -/
def parts : Set D.Part := D.classOf ⁻¹' s

def selectedClass (i : D.parts s) : s := ⟨D.classOf i.val, i.property⟩

theorem selectedClass_injective : Function.Injective (D.selectedClass s) :=
  fun _ _ h => Subtype.ext (D.classOf_injective (congrArg Subtype.val h))

theorem selectedClass_of_ne_zero {π : s} (hne : D.coefficient π ≠ 0) :
    π ∈ Set.range (D.selectedClass s) := by
  by_contra h
  apply hne
  apply D.coefficient_zero
  rintro ⟨i, hi⟩
  exact h ⟨⟨i, show D.classOf i ∈ s by rw [hi]; exact π.property⟩, Subtype.ext hi⟩

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ] (f : C_c(H, ℂ))

/-- The full operator, including the action of the commuting unitary. -/
def operator : D.E →L[ℂ] D.E :=
  integratedOperator μ D.isometry (fun x => (D.continuous x).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) ∘L
      D.U.toContinuousLinearEquiv.toContinuousLinearMap

/-- The operator compressed to the closed sum of the selected isotypic parts. -/
def compression : selectedSpan (D.parts s) →L[ℂ] selectedSpan (D.parts s) :=
  summandCompression _ (D.operator μ f)

def trace : ℂ := operatorTrace (D.compression s μ f)

private theorem part_trace (i : D.Part)
    (ht : IsTraceClass (summandCompression i.val (D.operator μ f))) :
    (D.classOf i).Traceable μ f ∧
    operatorTrace (summandCompression i.val (D.operator μ f)) =
      D.coefficient (D.classOf i) * (D.classOf i).character μ f := by
  rw [D.coefficient_classOf]
  have h := (D.model i).isotypicTrace_eq D.U D.commute μ f
  have hc (W : Submodule ℂ D.E) [CompleteSpace W]
      (he : isotypicPart D.ρ D.isometry (D.model i).P.space = W)
      (hW : IsTraceClass (summandCompression W (D.operator μ f))) :
      (D.classOf i).Traceable μ f ∧
      operatorTrace (summandCompression W (D.operator μ f)) =
        (D.model i).multiplicityTrace D.U D.commute * (D.classOf i).character μ f := by
    subst W
    exact h hW
  exact hc i.val (D.part_model i) ht

/-- Absolute character expansion of a trace-class compression. Only classes already
present in the action can contribute. -/
theorem expansion (ht : IsTraceClass (D.compression s μ f)) :
    (∀ π : s, D.coefficient π ≠ 0 → π.val.Traceable μ f) ∧
      HasSum (fun π : s => D.coefficient π * π.val.character μ f) (D.trace s μ f) := by
  obtain ⟨hc, hs⟩ := hasSum_trace_summandCompression_of_closure_iSup (selectedSpan (D.parts s))
    (fun i : D.parts s => i.val.val) (fun _ _ h => D.pairwise (Subtype.val_injective.ne h))
    rfl (D.operator μ f) ht
  constructor
  · intro π hπ
    obtain ⟨i, rfl⟩ := D.selectedClass_of_ne_zero s hπ
    exact (D.part_trace μ f i.val (hc i)).1
  · refine ((D.selectedClass_injective s).hasSum_iff (f := fun π : s =>
      D.coefficient π * π.val.character μ f) (fun π hπ => ?_)).mp ?_
    · rw [show D.coefficient π = 0 from by_contra fun hn =>
        hπ (D.selectedClass_of_ne_zero s hn), zero_mul]
    · exact hs.congr_fun fun i => (D.part_trace μ f i.val (hc i)).2.symm

end TraceTerm

end Langlands.TraceFormula.Ordinary
