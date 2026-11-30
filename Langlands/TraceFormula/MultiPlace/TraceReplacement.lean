import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.IsotypicTraceCompressionProof
import Langlands.TraceFormula.MultiPlace.ProductIntegration

/-! # Iterating the trace of a local factor -/

noncomputable section

universe uI uL uE

namespace Langlands.TraceFormula.MultiPlace

open Langlands.Analysis.OperatorIdeals

variable {I : Type uI} {L : I → Type uL} [∀ i, Group (L i)]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Successive local trace replacements give a single trace functional of the complementary
operator. A zero local operator with zero trace gives the identity directly. -/
theorem trace_prod_of_replacement (π : ∀ i, L i →* (E →L[ℂ] E))
    (X Q : I → E →L[ℂ] E) (t : I → ℂ)
    (hπ : Pairwise fun i j => ∀ g h, Commute (π i g) (π j h))
    (hX : Pairwise fun i j => ∀ h, Commute (X i) (π j h))
    (hQ : ∀ i Y, (∀ g, Commute Y (π i g)) → Commute (Q i) Y)
    (hreplace : ∀ i Y, (∀ g, Commute Y (π i g)) → IsTraceClass (X i * Y) →
      (X i = 0 ∧ t i = 0) ∨
      (IsTraceClass (Q i * Y) ∧ operatorTrace (X i * Y) = t i * operatorTrace (Q i * Y)))
    (l : List I) (hl : l.Nodup) (Y : E →L[ℂ] E)
    (hY : ∀ i ∈ l, ∀ g, Commute Y (π i g))
    (hTC : IsTraceClass ((l.map X).prod * Y)) :
    operatorTrace ((l.map X).prod * Y) = (l.map t).prod * operatorTrace ((l.map Q).prod * Y) := by
  induction l generalizing Y with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc] at hTC ⊢
    obtain ⟨hi, hli⟩ := List.nodup_cons.mp hl
    have hne (j : I) (hj : j ∈ l) : i ≠ j := fun h => hi (h ▸ hj)
    have htailComm (g : L i) : Commute ((l.map X).prod * Y) (π i g) := by
      apply Commute.mul_left _ (hY i (List.mem_cons_self) g)
      refine Commute.list_prod_left _ _ ?_
      intro T hT
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
      exact hX (hne j hj).symm g
    rcases hreplace i _ htailComm hTC with ⟨h0, ht0⟩ | ⟨hT, htrace⟩
    · simp only [h0, ht0, zero_mul, operatorTrace_zero]
    · have hQi (j : I) (hne : i ≠ j) (g : L j) : Commute (Q i) (π j g) :=
        hQ i _ (fun z => hπ hne.symm g z)
      have hQX : Commute (Q i) (l.map X).prod := by
        refine Commute.list_prod_right _ _ ?_
        intro T hT
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
        exact hQ i _ (hX (hne j hj).symm)
      have hQQ : Commute (Q i) (l.map Q).prod := by
        refine Commute.list_prod_right _ _ ?_
        intro T hT
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hT
        exact (hQ j _ (hQi j (hne j hj))).symm
      have hQY (j : I) (hj : j ∈ l) (g : L j) : Commute (Q i * Y) (π j g) :=
        (hQi j (hne j hj) g).mul_left (hY j (List.mem_cons_of_mem _ hj) g)
      have hmoveX : Q i * ((l.map X).prod * Y) = (l.map X).prod * (Q i * Y) := by
        rw [← mul_assoc, hQX.eq, mul_assoc]
      have hmoveQ : Q i * ((l.map Q).prod * Y) = (l.map Q).prod * (Q i * Y) := by
        rw [← mul_assoc, hQQ.eq, mul_assoc]
      rw [hmoveX] at hT htrace
      rw [htrace, ih hli (Q i * Y) hQY hT, ← hmoveQ]

section Integrated

open MeasureTheory Langlands.Archimedean

variable {M : Type uL} [Group M] [TopologicalSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The replacement law for a local trace uses the integrated action on the global carrier. -/
def ReplacesLocalTrace (μ : Measure M) (π : M →* (E →L[ℂ] E))
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous (fun g => π g x))
    (Q : E →L[ℂ] E) (f : M → ℂ) (t : ℂ) : Prop :=
  let X := integrate μ π hn (fun x => (hc x).aestronglyMeasurable) f
  ∀ Y, (∀ g, Commute Y (π g)) → IsTraceClass (X * Y) →
    (X = 0 ∧ t = 0) ∨
    (IsTraceClass (Q * Y) ∧ operatorTrace (X * Y) = t * operatorTrace (Q * Y))

/-- An irreducible unitary model with total intertwiner ranges supplies one replacement
projection for all its trace-class test operators. -/
theorem exists_trace_replacement (μ : Measure M)
    (π : M →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : ∀ x, Continuous (fun g => π g x))
    (σ : M →* (H →L[ℂ] H)) (hs : ∀ g x, ‖σ g x‖ = ‖x‖)
    (hsc : ∀ x, Continuous (fun g => σ g x)) (hirr : IsTopologicallyIrreducible σ)
    (hspan : (Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners σ π) (x : H),
      z = T.val x}).topologicalClosure = ⊤) :
    ∃ Q : E →L[ℂ] E, (∀ Y, (∀ g, Commute Y (π g)) → Commute Q Y) ∧
      ∀ f : M → ℂ,
        let X := integrate μ σ hs (fun x => (hsc x).aestronglyMeasurable) f
        IsTraceClass X → ReplacesLocalTrace μ π hn hc Q f (operatorTrace X) := by
  obtain ⟨Q, hQ, hrep⟩ := isotypicTraceCompression σ π
    (fun g => (LinearMap.norm_map_iff_inner_map_map (σ g)).mp (hs g))
    (fun g => (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hn g)) hirr hspan
  refine ⟨Q, hQ, fun f => ?_⟩
  let A := integrate μ σ hs (fun x => (hsc x).aestronglyMeasurable) f
  let X := integrate μ π hn (fun x => (hc x).aestronglyMeasurable) f
  have hAX : ∀ (T : boundedIntertwiners σ π) (x : H), X (T.val x) = T.val (A x) :=
    fun T x => integrate_intertwine μ π hn _ σ hs _ T.val T.property f x
  obtain ⟨hzero, hfac⟩ := hrep A X hAX
  change IsTraceClass A → ReplacesLocalTrace μ π hn hc Q f (operatorTrace A)
  intro hA
  change ∀ Y, (∀ g, Commute Y (π g)) → IsTraceClass (X * Y) → _
  intro Y hY hXY
  by_cases h : A = 0
  · exact Or.inl ⟨hzero h, by rw [h, operatorTrace_zero]⟩
  · exact Or.inr (hfac Y hY h hA hXY)

end Integrated

end Langlands.TraceFormula.MultiPlace
