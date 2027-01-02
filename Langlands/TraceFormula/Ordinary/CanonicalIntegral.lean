import Langlands.TraceFormula.Ordinary.CanonicalRay

/-! # Absolute convergence for the original global weights at a fixed radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

open Langlands.GMFamily Langlands.Analysis.OperatorIdeals Filter MeasureTheory
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.LocalNormalization

open OutsideSplitting ChamberSplitting WeightedCharacter ParabolicFactorization.RegularDomain

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} (Z : LocalNormalization D N) (T : A.ParabolicFactorization D)

/-- Geometric and analytic data for one ambient Levi. The forward blocks
are given before choosing a test or extending split weights off fixed vectors. -/
structure ForwardModel where
  rays : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M), Z.CanonicalRay T i k σ
  interval : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M))
  picture : ∀ M h (σ : (C.component M).support t), ∀ᵐ η ∂P.axis h, A.OutsidePicture M h σ η
  compact : ∀ M h, A.CompactModel M h
  casimir : ∀ M (h : M ≤ N) (σ : C.Spherical M), A.CasimirAction D h σ

namespace ForwardModel

variable {Z T} (X : Z.ForwardModel T) (hp : ∀ M, (C.component M).FiniteProfiles t)
  (H : D.HeightPairing) (f : L.Tests N)

local notation "E" => T.chambers.extended.intertwining T.chambers.localWeights
local notation "G" => T.chambers.original.system.atLevel

include X hp H in
theorem integrable (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) :
    Integrable (D.fullTerm i k σ ((E M (i.trans k)).localTrace f i k σ)) (P.axis (i.trans k)) :=
  CanonicalRay.integrable X.rays X.interval X.compact hp f i k σ (X.casimir M _ σ) H

include X hp in
theorem summable_full (i : M ≤ K) (k : K ≤ N) :
    Summable (fun σ => ∫ η, ‖D.fullTerm i k σ ((E M (i.trans k)).localTrace f i k σ) η‖
      ∂P.axis (i.trans k)) := by
  have hf := (X.compact M (i.trans k)).finite_level (hp M) f
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro σ hσ
  have hz (η : L.RelativeTwists (i.trans k)) : ((E M (i.trans k)).induced σ.val η).action f = 0 := by
    by_contra hn
    exact hσ (hf.mem_toFinset.mpr ⟨η,hn⟩)
  have ht (η) : (E M (i.trans k)).localTrace f i k σ η = 0 := by
    change operatorTrace (_ ∘L ((E M (i.trans k)).induced σ.val η).action f) = 0
    rw [hz, ContinuousLinearMap.comp_zero, operatorTrace_zero]
  simp only [OutsideData.fullTerm, ht, mul_zero, norm_zero, integral_zero]

variable (M : S.Levi) (h : M ≤ N)

include X H in
theorem original_ae (σ : (C.component M).support t) :
    (E M h).globalTerm f σ =ᵐ[P.axis h] fun η =>
      (C.component M).data.aDisc σ.val * (G M h σ η).trace f :=
  (trace_reweight (T.chambers.agree H X.interval) f M h ⟨σ.val, σ.property.1⟩).mono
    fun _ he => congrArg ((C.component M).data.aDisc σ.val * ·) he

include X hp H in
theorem original_integrable (σ : (C.component M).support t) :
    Integrable (fun η => (C.component M).data.aDisc σ.val * (G M h σ η).trace f) (P.axis h) := by
  by_cases e : (C.level M).Unramified σ.val
  · let τ : C.Spherical M := ⟨σ,e⟩
    have he : (E M h).globalTerm f σ =ᵐ[P.axis h] fun η =>
        ∑ K, (E M h).pieceTerm D f τ K η :=
      (T.chambers.original.reweight_split T.chambers.localWeights D M h τ).mono
        fun η hs => (E M h).trace_split D f τ η hs
    have hi := (E M h).integrable_piece D f (fun K i k ρ => X.integrable hp H f i k ρ) τ
    exact (integrable_finsetSum _ (fun K _ => hi K)).congr
      (he.symm.trans (X.original_ae H f M h σ))
  · refine (integrable_zero _ _ _).congr ?_
    filter_upwards [X.picture M h σ] with η hη
    have hz : (G M h σ η).action f = 0 := A.ramified M h σ η hη e f
    rw [WeightedOperators.trace_zero_of_action _ _ hz, mul_zero, Pi.zero_apply]

include X hp in
theorem original_summable :
    Summable (fun σ : (C.component M).support t =>
      ∫ η, ‖(C.component M).data.aDisc σ.val * (G M h σ η).trace f‖ ∂P.axis h) := by
  let j : (C.component M).support t → (C.component M).unrestricted t :=
    fun σ => ⟨σ.val, σ.property.1⟩
  have hj : Function.Injective j := fun _ _ e =>
    Subtype.ext (congrArg (fun π : (C.component M).unrestricted t => π.val) e)
  have hf := ((X.compact M h).finite_action (hp M) ((L.atLevi N).lift f)).preimage hj.injOn
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro σ hσ
  have hz (η : L.RelativeTwists h) : (G M h σ η).action f = 0 := by
    by_contra hn
    exact hσ (hf.mem_toFinset.mpr ⟨η,hn⟩)
  simp only [WeightedOperators.trace_apply, hz, ContinuousLinearMap.comp_zero, operatorTrace_zero,
    mul_zero, norm_zero, integral_zero]

include X hp H in
/-- Integrate each split term along the complementary relative axis. -/
theorem integral_sum (W : L.CharacterData.{0,v}) (hn : D.NormalizedAxes)
    (hc : ∀ (K : S.Levi) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
      ∀ᵐ ξ ∂P.axis i, (∫ ψ, (A.intertwining T.chambers.localWeights M h).localTrace f i k σ
        (D.join i k (ξ, ψ)) ∂P.axis k) = W.weighted N K k (P.branch i (C.inside M σ) ξ) f) :
    (∑' σ : (C.component M).support t,
      ∫ η, (C.component M).data.aDisc σ.val * (G M h σ η).trace f ∂P.axis h) =
      ∑' σ : C.Spherical M, ∑ K, D.splitTerm W N M f K σ := by
  refine Eq.trans (tsum_congr fun σ => integral_congr_ae (X.original_ae H f M h σ).symm) ?_
  exact (E M h).integral_sum D W f H hn (fun K i k σ => X.integrable hp H f i k σ) hc
    (fun σ hr => (X.picture M h σ).mono fun η hη => A.ramified M h σ η hη hr f)
    (T.chambers.original.reweight_split T.chambers.localWeights D M h)

end ForwardModel
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.LocalNormalization
