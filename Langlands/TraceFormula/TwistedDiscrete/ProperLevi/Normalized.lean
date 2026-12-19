import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder
import Langlands.TraceFormula.TwistedDiscrete.Selection
import Langlands.TraceFormula.TwistedDiscrete.SelectionFourierCoefficient
import Langlands.Analysis.TraceClassKernelDiagonalCore

/-! # The proper Levi remainder in the normalized expansion at `X = 0`

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1205–1206. The discrete part of the trace formula is the Fourier coefficient at `X = 0`
of `λ ↦ tr π_{disc,ν,λ}(c^V)(f)` on the selected part. This module applies the selection by
`ν` and `c^V` (`Selection.selectedParts`), the twist by the height characters `λ_p` and the
Fourier coefficient at `X = 0` (`SelectionFourierCoefficient`) to every term of the expansion
of `ProperLevi.Remainder`:

* `selectedSpan_selectedParts`: for the selection by `ν` and `c^V`, the compressions of the
  expansion are taken on the selected subspace `selectedSubspace`;
* `weightedTrace_independent_selected`: the independence of the weighted traces holds for the
  selected subspaces themselves, with no hypothesis on the selected spans;
* `ProperTerms.remainderAt` and `expansionAt`: the remainder and the expansion for the
  height-twisted operators `π_{λ_p}(f)`;
* `FourierInput.integral_trace`: under a domination of the diagonal coefficients, the trace of
  each term is integrable in `λ` and its integral is the trace for the slice `f(·, 0)`;
  `fourierInput_of_finiteDimensional`: the domination holds on finite-dimensional spaces;
* `discreteTermSeparation_fourier`: the Fourier coefficient at `X = 0` of the expansion
  separates as the selected trace of the class `M = G` plus the remainder `R` of the slices;
  `discreteTermSeparation_fourier_of_finiteDimensional`: the same with no domination
  hypothesis when the selected spans are finite-dimensional.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.Endoscopy.RationalPullback Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.TraceFormula.L2Factorization MeasureTheory
open scoped RealInnerProductSpace

universe uG uH uK uI uA uM uL uV uB

section Selected

open scoped Manifold ContDiff TensorProduct

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] (I : ModelWithCorners ℝ A HM) [I.Boundaryless]
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For the selection by `ν` and `c^V`, the closed span of the selected isotypic parts is the
selected subspace. -/
theorem selectedSpan_selectedParts (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) :
    selectedSpan (selectedParts I ρ hρ ι ν K GV c) = selectedSubspace I ρ hρ ι ν K GV c :=
  rfl

/-- The selected subspace is closed, hence complete. -/
instance selectedSubspace.completeSpace (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) : CompleteSpace (selectedSubspace I ρ hρ ι ν K GV c) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- **Independence of the weighted traces for the selected subspaces.** With the data of
`weightedTrace_independent` (`A = M_{P'|P}(0)` a unitary intertwiner, the transport of `γ_ω`
and the cocycle relation), the selected compression of `ρ_{P'}(f) M' T'` on the selected
subspace of `ρ'` is trace class when that of `ρ_P(f) M T` on the selected subspace of `ρ` is,
with the same trace: `A` carries the one selected subspace onto the other. -/
theorem weightedTrace_independent_selected [MeasurableSpace G] (μ : Measure G)
    {H' HQ HQ' : Type uH} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ] [NormedAddCommGroup HQ']
    [InnerProductSpace ℂ HQ']
    (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hmeas : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ hρ g x) μ)
    (ρ' : Representation ℂ G H') (hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖)
    (hmeas' : ∀ x, AEStronglyMeasurable (fun g => boundedAction ρ' hρ' g x) μ)
    (T : H ≃ₗᵢ[ℂ] HQ) (M : HQ ≃ₗᵢ[ℂ] H) (T' : H' ≃ₗᵢ[ℂ] HQ') (M' : HQ' ≃ₗᵢ[ℂ] H')
    (A : H ≃ₗᵢ[ℂ] H') (hA : ∀ g x, A (ρ g x) = ρ' g (A x)) (B : HQ ≃ₗᵢ[ℂ] HQ')
    (htransport : ∀ x, T' (A x) = B (T x)) (hcocycle : ∀ y, M' (B y) = A (M y))
    (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) (f : G → ℂ) (hf : Integrable f μ)
    (htr : IsTraceClass (summandCompression (selectedSubspace I ρ hρ ι ν K GV c)
      (testOperator μ ρ hρ hmeas f hf ∘L
        (T.trans M).toContinuousLinearEquiv.toContinuousLinearMap))) :
    IsTraceClass (summandCompression (selectedSubspace I ρ' hρ' ι ν K GV c)
      (testOperator μ ρ' hρ' hmeas' f hf ∘L
        (T'.trans M').toContinuousLinearEquiv.toContinuousLinearMap)) ∧
    operatorTrace (summandCompression (selectedSubspace I ρ' hρ' ι ν K GV c)
      (testOperator μ ρ' hρ' hmeas' f hf ∘L
        (T'.trans M').toContinuousLinearEquiv.toContinuousLinearMap)) =
    operatorTrace (summandCompression (selectedSubspace I ρ hρ ι ν K GV c)
      (testOperator μ ρ hρ hmeas f hf ∘L
        (T.trans M).toContinuousLinearEquiv.toContinuousLinearMap)) := by
  have key : ∀ (S' : Submodule ℂ H') [CompleteSpace S'],
      (selectedSubspace I ρ hρ ι ν K GV c).map (A.toLinearEquiv : H →ₗ[ℂ] H') = S' →
      IsTraceClass (summandCompression S' (testOperator μ ρ' hρ' hmeas' f hf ∘L
        (T'.trans M').toContinuousLinearEquiv.toContinuousLinearMap)) ∧
      operatorTrace (summandCompression S' (testOperator μ ρ' hρ' hmeas' f hf ∘L
        (T'.trans M').toContinuousLinearEquiv.toContinuousLinearMap)) =
      operatorTrace (summandCompression (selectedSubspace I ρ hρ ι ν K GV c)
        (testOperator μ ρ hρ hmeas f hf ∘L
          (T.trans M).toContinuousLinearEquiv.toContinuousLinearMap)) := by
    intro S' _ hS'
    subst hS'
    exact weightedTrace_independent μ ρ hρ hmeas ρ' hρ' hmeas' T M T' M' A hA B htransport
      hcocycle _ f hf htr
  exact key _ (selectedSubspace_map_linearIsometryEquiv ρ hρ ρ' hρ' ι ν K GV c A hA)

end Selected

/-- A finite weighted sum of integrable functions is integrable, with the weighted sum of the
integrals as integral. -/
theorem integral_weighted_sum {X : Type uV} [MeasurableSpace X] {ν : Measure X} {γ : Type*}
    [Fintype γ] (c : γ → ℂ) (t : γ → X → ℂ) (T : γ → ℂ) (ht : ∀ k, Integrable (t k) ν)
    (hT : ∀ k, ∫ p, t k p ∂ν = T k) :
    Integrable (fun p => ∑ k, c k * t k p) ν ∧ ∫ p, (∑ k, c k * t k p) ∂ν = ∑ k, c k * T k := by
  refine ⟨integrable_finsetSum _ fun k _ => (ht k).const_mul (c k), ?_⟩
  rw [integral_finsetSum _ fun k _ => (ht k).const_mul (c k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, hT]

section Fourier

variable {G : Type uG} [Group G] [MeasurableSpace G] (μ : Measure G) [SFinite μ]
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The domination input of one term.** On a closed subspace `W` (the selected span) with a
Hilbert basis `e`, for the twisted operator `U` of the term and a test `F` on `G¹ × 𝔞`: the
compressions of `π_{λ_p}(F) U` are trace class for every `p`, the compression of
`ρ(F(·, 0)) U` is trace class, and the diagonal coefficients are dominated,
`∑_j ∫ |⟪e_j, π_{λ_p}(F) U e_j⟫| dp < ∞`. -/
def FourierInput {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ) {F : G × V → ℂ}
    (hF : Integrable F (μ.prod volume))
    (hFh : Integrable (fun z : G × V => heightFourier F z.2 z.1) (μ.prod volume))
    (h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => F (g, a)) 0)
    (W : Submodule ℂ H) [CompleteSpace W] (U : H →L[ℂ] H) {β : Type uB}
    (e : HilbertBasis β ℂ W) : Prop :=
  (∀ p, IsTraceClass (summandCompression W (heightTwistedOperator μ hρ hm hF p ∘L U))) ∧
    IsTraceClass (summandCompression W
      (integratedOperator μ hρ hm (fun g => F (g, 0)) (integrable_slice μ hF hFh h0) ∘L U)) ∧
    Summable fun j => ∫ p, ‖inner ℂ (e j : H) (heightTwistedOperator μ hρ hm hF p (U (e j)))‖

variable {μ}

/-- **Convergence and the Fourier coefficient at `X = 0` of one term.** Under the domination
input, `p ↦ tr(P_W π_{λ_p}(F) U)` is integrable and its integral is `tr(P_W ρ(F(·, 0)) U)`. -/
theorem FourierInput.integral_trace {ρ : Representation ℂ G H} {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖}
    {hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ} {F : G × V → ℂ}
    {hF : Integrable F (μ.prod volume)}
    {hFh : Integrable (fun z : G × V => heightFourier F z.2 z.1) (μ.prod volume)}
    {h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => F (g, a)) 0}
    {W : Submodule ℂ H} [CompleteSpace W] {U : H →L[ℂ] H} {β : Type uB} [Countable β]
    {e : HilbertBasis β ℂ W} (h : FourierInput μ hρ hm hF hFh h0 W U e) :
    Integrable (fun p => operatorTrace
      (summandCompression W (heightTwistedOperator μ hρ hm hF p ∘L U))) volume ∧
    ∫ p, operatorTrace (summandCompression W (heightTwistedOperator μ hρ hm hF p ∘L U)) =
      operatorTrace (summandCompression W
        (integratedOperator μ hρ hm (fun g => F (g, 0)) (integrable_slice μ hF hFh h0) ∘L U)) := by
  obtain ⟨hT, hT0, hsum⟩ := h
  have hp : ∀ p, operatorTrace (summandCompression W (heightTwistedOperator μ hρ hm hF p ∘L U)) =
      ∑' j, inner ℂ (e j : H) (heightTwistedOperator μ hρ hm hF p (U (e j))) := fun p => by
    rw [(operatorTraceBasis W _ β e (hT p)).2, traceIn]
    simp only [inner_summandCompression, ContinuousLinearMap.comp_apply]
  have hint : ∀ j, Integrable
      (fun p => inner ℂ (e j : H) (heightTwistedOperator μ hρ hm hF p (U (e j)))) volume :=
    fun j => by
      have hw := integrable_weight_smul_heightTwistedOperator μ hρ hm hF hFh (fun _ => (1 : ℂ))
        continuous_const (fun _ => norm_one) (U (e j))
      simp only [one_smul] at hw
      exact hw.const_inner (e j : H)
  refine ⟨?_, ?_⟩
  · exact (KernelDiagonal.integrable_tsum_of_summable_integral_norm hint hsum).congr
      (Filter.Eventually.of_forall fun p => (hp p).symm)
  · have h := integral_fourierChar_mul_operatorTrace μ hρ hm hF hFh h0 W U e hT hT0 hsum
    simpa only [inner_zero_right, AddChar.map_zero_eq_one, Circle.coe_one, one_mul] using h

/-- **The domination input on a finite-dimensional space.** If `W` is finite-dimensional and
`e` a finite Hilbert basis of `W`, every compression is trace class and the domination holds:
each diagonal coefficient `p ↦ ⟪e_j, π_{λ_p}(F) U e_j⟫` is integrable since the height Fourier
transform of `F` is integrable. -/
theorem fourierInput_of_finiteDimensional {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)
    {F : G × V → ℂ} (hF : Integrable F (μ.prod volume))
    (hFh : Integrable (fun z : G × V => heightFourier F z.2 z.1) (μ.prod volume))
    (h0 : ∀ᵐ g ∂μ, ContinuousAt (fun a => F (g, a)) 0)
    (W : Submodule ℂ H) [CompleteSpace W] [FiniteDimensional ℂ W] (U : H →L[ℂ] H)
    {β : Type uB} [Finite β] (e : HilbertBasis β ℂ W) :
    FourierInput μ hρ hm hF hFh h0 W U e :=
  ⟨fun _ => isTraceClass_of_finiteDimensional _, isTraceClass_of_finiteDimensional _,
    Summable.of_finite⟩

section Terms

variable {θ : G ≃* G} {ω : G →* Circle} {a : G} {GF : Subgroup G}
  {κ : Type uK} {levi : κ → LeviDatum G GF θ}
  {HP : κ → Type uH} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type uH} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]

namespace ProperTerms

variable (P : ProperTerms μ θ ω a GF levi HP HQ)

omit [SFinite μ] in
/-- The orbit maps of the representations of the proper terms are measurable. -/
theorem aestronglyMeasurable (l : κ) (x : HP l) :
    AEStronglyMeasurable (fun g => P.ρP l g x) μ :=
  (P.measurable l x).congr
    (Filter.Eventually.of_forall fun g => boundedAction_apply (P.ρP l) (P.norm_ρP l) g x)

/-- The selected compression of `π_{λ_p}(F) ∘ M_{P|u.P}(0) ∘ γ_ω` of the regular class `i`. -/
def compressionAt (i : Σ l, RegularClass (levi l)) {F : G × V → ℂ}
    (hF : Integrable F (μ.prod volume)) (p : V) :
    selectedSpan (P.selected i.1) →L[ℂ] selectedSpan (P.selected i.1) :=
  summandCompression (selectedSpan (P.selected i.1))
    (heightTwistedOperator μ (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) hF p ∘L
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- **The remainder at the height character `λ_p`**:
`R_{λ_p}(F) = ∑_{(M, u)} w(M)⁻¹ |det(u - 1 | 𝔞_M/𝔞_G)|⁻¹ tr(P_S π_{λ_p}(F) M_{P|u.P}(0) γ_ω)`. -/
def remainderAt {F : G × V → ℂ} (hF : Integrable F (μ.prod volume)) (p : V) : ℂ :=
  ∑ i : Σ l, RegularClass (levi l),
    ((levi i.1).coefficient i.2.val : ℂ) * operatorTrace (P.compressionAt i hF p)

/-- **The Fourier coefficient at `X = 0` of the remainder.** If every proper term satisfies the
domination input, then `λ ↦ R_λ(F f)` is integrable and its integral is the remainder `R` of the
slices `F f (·, 0)`. -/
theorem integral_remainderAt {ι : Type uI} (F : ι → G × V → ℂ)
    (hF : ∀ f, Integrable (F f) (μ.prod volume))
    (hFh : ∀ f, Integrable (fun z : G × V => heightFourier (F f) z.2 z.1) (μ.prod volume))
    (h0 : ∀ f, ∀ᵐ g ∂μ, ContinuousAt (fun a => F f (g, a)) 0)
    {βP : κ → Type uB} [∀ l, Countable (βP l)]
    (eP : ∀ l, HilbertBasis (βP l) ℂ (selectedSpan (P.selected l))) (f : ι)
    (hP : ∀ i : Σ l, RegularClass (levi l), FourierInput μ (P.norm_ρP i.1)
      (P.aestronglyMeasurable i.1) (hF f) (hFh f) (h0 f) (selectedSpan (P.selected i.1))
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap (eP i.1)) :
    Integrable (P.remainderAt (hF f)) volume ∧
    ∫ p, P.remainderAt (hF f) p =
      P.remainder (fun f g => F f (g, 0)) (fun f => integrable_slice μ (hF f) (hFh f) (h0 f)) f := by
  have hc : ∀ i : Σ l, RegularClass (levi l),
      P.compression (fun f g => F f (g, 0)) (fun f => integrable_slice μ (hF f) (hFh f) (h0 f))
        i f =
      summandCompression (selectedSpan (P.selected i.1))
        (integratedOperator μ (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) (fun g => F f (g, 0))
          (integrable_slice μ (hF f) (hFh f) (h0 f)) ∘L
          (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap) := fun i => rfl
  have h := integral_weighted_sum
    (fun i : Σ l, RegularClass (levi l) => ((levi i.1).coefficient i.2.val : ℂ))
    (fun i p => operatorTrace (P.compressionAt i (hF f) p)) _
    (fun i => ((hP i).integral_trace).1) (fun i => ((hP i).integral_trace).2)
  refine ⟨h.1, ?_⟩
  simp only [ProperTerms.remainder, hc]
  exact h.2

end ProperTerms

variable [Fintype κ] [∀ l, Fintype (RegularClass (levi l))]

/-- **The expansion at the height character `λ_p`**: the selected trace of `π_{λ_p}(F) U` for the
class `M = G` plus the remainder `R_{λ_p}(F)`. -/
def expansionAt (LG : LeviDatum G GF θ) [Fintype (RegularClass LG)] {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ)
    (U : H ≃ₗᵢ[ℂ] H) (S : Set (isotypicParts ρ hρ)) (P : ProperTerms μ θ ω a GF levi HP HQ)
    {F : G × V → ℂ} (hF : Integrable F (μ.prod volume)) (p : V) : ℂ :=
  (∑ q : RegularClass LG, (LG.coefficient q.val : ℂ) *
    operatorTrace (summandCompression (selectedSpan S)
      (heightTwistedOperator μ hρ hm hF p ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))) +
    P.remainderAt hF p

/-- **Separation of the normalized discrete term.** For tests `F f` on `G¹ × 𝔞` whose height
Fourier transforms are integrable and which are continuous at `X = 0` in the height, and under
the domination input for the class `M = G` and for every proper term, the Fourier coefficient
at `X = 0` of `λ ↦` (the expansion at `λ`) is the selected trace of `ρ(F f (·, 0)) U` plus the
remainder `R` of the slices `F f (·, 0)`. -/
theorem discreteTermSeparation_fourier (LG : LeviDatum G GF θ) [Fintype (RegularClass LG)]
    (hMF : LG.MF = GF) (htop : LG.aG = ⊤) (hθ : ∀ x, θ x ∈ GF ↔ x ∈ GF)
    {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ) (U : H ≃ₗᵢ[ℂ] H)
    (S : Set (isotypicParts ρ hρ)) (P : ProperTerms μ θ ω a GF levi HP HQ)
    {ι : Type uI} (F : ι → G × V → ℂ) (hF : ∀ f, Integrable (F f) (μ.prod volume))
    (hFh : ∀ f, Integrable (fun z : G × V => heightFourier (F f) z.2 z.1) (μ.prod volume))
    (h0 : ∀ f, ∀ᵐ g ∂μ, ContinuousAt (fun a => F f (g, a)) 0)
    {β : Type uB} [Countable β] (e : HilbertBasis β ℂ (selectedSpan S))
    (hG : ∀ f, FourierInput μ hρ hm (hF f) (hFh f) (h0 f) (selectedSpan S)
      U.toContinuousLinearEquiv.toContinuousLinearMap e)
    {βP : κ → Type uB} [∀ l, Countable (βP l)]
    (eP : ∀ l, HilbertBasis (βP l) ℂ (selectedSpan (P.selected l)))
    (hP : ∀ f, ∀ i : Σ l, RegularClass (levi l), FourierInput μ (P.norm_ρP i.1)
      (P.aestronglyMeasurable i.1) (hF f) (hFh f) (h0 f) (selectedSpan (P.selected i.1))
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap (eP i.1)) :
    DiscreteTermSeparation (fun f => ∫ p, expansionAt LG hρ hm U S P (hF f) p)
      (P.remainder (fun f g => F f (g, 0)) (fun f => integrable_slice μ (hF f) (hFh f) (h0 f)))
      (fun f => integratedOperator μ hρ hm (fun g => F f (g, 0))
        (integrable_slice μ (hF f) (hFh f) (h0 f)))
      U S := by
  have hslice := fun f => integrable_slice μ (hF f) (hFh f) (h0 f)
  have key : (fun f => ∫ p, expansionAt LG hρ hm U S P (hF f) p) =
      expansion LG ρ hρ (aestronglyMeasurable_boundedAction μ hρ hm) U S
        (fun f g => F f (g, 0)) hslice P := by
    funext f
    obtain ⟨hGi, hGe⟩ := (hG f).integral_trace
    obtain ⟨hRi, hRe⟩ := P.integral_remainderAt F hF hFh h0 eP f (hP f)
    have hsumG := integral_weighted_sum (fun q : RegularClass LG => (LG.coefficient q.val : ℂ))
      (fun _ p => operatorTrace (summandCompression (selectedSpan S)
        (heightTwistedOperator μ hρ hm (hF f) p ∘L
          U.toContinuousLinearEquiv.toContinuousLinearMap))) _ (fun _ => hGi) (fun _ => hGe)
    unfold expansionAt
    rw [integral_add hsumG.1 hRi, hsumG.2, hRe]
    rfl
  rw [key]
  exact discreteTermSeparation_expansion LG hMF htop hθ ρ hρ _ U S _ hslice P
    (fun f => (hG f).2.1)

/-- **Separation of the normalized discrete term for finite-dimensional selected spans.** When
the selected span of the class `M = G` and those of the proper classes are finite-dimensional,
the domination inputs hold, and the Fourier coefficient at `X = 0` of the expansion is the
selected trace of `ρ(F f (·, 0)) U` plus the remainder `R` of the slices. -/
theorem discreteTermSeparation_fourier_of_finiteDimensional (LG : LeviDatum G GF θ)
    [Fintype (RegularClass LG)] (hMF : LG.MF = GF) (htop : LG.aG = ⊤)
    (hθ : ∀ x, θ x ∈ GF ↔ x ∈ GF) {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ) (U : H ≃ₗᵢ[ℂ] H)
    (S : Set (isotypicParts ρ hρ)) (P : ProperTerms μ θ ω a GF levi HP HQ)
    {ι : Type uI} (F : ι → G × V → ℂ) (hF : ∀ f, Integrable (F f) (μ.prod volume))
    (hFh : ∀ f, Integrable (fun z : G × V => heightFourier (F f) z.2 z.1) (μ.prod volume))
    (h0 : ∀ f, ∀ᵐ g ∂μ, ContinuousAt (fun a => F f (g, a)) 0)
    [FiniteDimensional ℂ (selectedSpan S)]
    [∀ l, FiniteDimensional ℂ (selectedSpan (P.selected l))] :
    DiscreteTermSeparation (fun f => ∫ p, expansionAt LG hρ hm U S P (hF f) p)
      (P.remainder (fun f g => F f (g, 0)) (fun f => integrable_slice μ (hF f) (hFh f) (h0 f)))
      (fun f => integratedOperator μ hρ hm (fun g => F f (g, 0))
        (integrable_slice μ (hF f) (hFh f) (h0 f)))
      U S := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (selectedSpan S)
  have : Finite s := b.orthonormal.linearIndependent.finite
  have hb : ∀ l, ∃ (t : Set (selectedSpan (P.selected l)))
      (c : HilbertBasis t ℂ (selectedSpan (P.selected l))), ⇑c = (↑) :=
    fun l => exists_hilbertBasis ℂ _
  choose sP bP _ using hb
  have hfin : ∀ l, Finite (sP l) := fun l => (bP l).orthonormal.linearIndependent.finite
  exact discreteTermSeparation_fourier LG hMF htop hθ hρ hm U S P F hF hFh h0 b
    (fun f => fourierInput_of_finiteDimensional hρ hm _ _ _ _ _ b) bP
    (fun f i => fourierInput_of_finiteDimensional _ _ _ _ _ _ _ (bP i.1))

end Terms

end Fourier

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
