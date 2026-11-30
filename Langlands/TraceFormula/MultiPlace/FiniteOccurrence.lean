import Langlands.TraceFormula.MultiPlace.ProductIntegration
import Langlands.TraceFormula.MultiPlace.TraceReplacement
import Langlands.TraceFormula.MultiPlace.UnitaryOccurrence
import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Representation.Archimedean.SmoothVectors

/-! # Hilbert models of finite-place occurrences -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Archimedean
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.MultiPlace

universe uM uE uV

variable {M : Type uM} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [LocallyCompactSpace M]
  [TotallyDisconnectedSpace M] [SecondCountableTopology M]
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : M →* (E →L[ℂ] E)) (ρ : Representation ℂ M V)
  (μloc : Measure M) [μloc.IsHaarMeasure]
  (hπn : ∀ g x, ‖π g x‖ = ‖x‖) (hπc : ∀ x, Continuous fun g => π g x)
  (hρ : IsAdmissible ρ) (hρi : Representation.IsIrreducible ρ)
  (j : V →ₗ[ℂ] E) (hj : ∀ g x, j (ρ g x) = π g (j x)) (hj0 : j ≠ 0)

include hj in
omit [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M] [SecondCountableTopology M]
  [CompleteSpace E] in
/-- The closure of an equivariant range is invariant under the local action. -/
theorem occurrence_closure_invariant (g : M) :
    ∀ x ∈ (LinearMap.range j).topologicalClosure, π g x ∈ (LinearMap.range j).topologicalClosure :=
  closureRange_invariant π ρ (MonoidHom.id M) j hj g

local notation "W" => Submodule.topologicalClosure (LinearMap.range j)
local notation "hW" => occurrence_closure_invariant π ρ j hj
local notation "σ" => restrictAction π W hW

include μloc hπn hπc hρ hρi hj hj0 in
/-- The closure of a finite-place occurrence of an irreducible admissible representation
is topologically irreducible. -/
theorem isTopologicallyIrreducible_occurrenceClosure : IsTopologicallyIrreducible σ := by
  have hWi (g : M) (x y : E) : inner ℂ (π g x) (π g y) = inner ℂ x y :=
    (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hπn g) x y
  have hW0 : W ≠ ⊥ := by
    intro h
    apply hj0
    ext1 v
    have hv : j v ∈ W := (LinearMap.range j).le_topologicalClosure ⟨v, rfl⟩
    rw [h] at hv
    exact (Submodule.mem_bot ℂ).mp hv
  let : CompleteSpace W := (LinearMap.range j).isClosed_topologicalClosure.completeSpace_coe
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hW0, restrictAction_irreducible π W hW ?_⟩
  intro Q hQle hQc hQi
  let : CompleteSpace Q := hQc.completeSpace_coe
  let P := Q.starProjection
  have hP (g : M) (x : E) : P (π g x) = π g (P x) :=
    starProjection_commute π hWi Q g (hQi g) (hQi g⁻¹) x
  have hjinj := injective_of_isIrreducible π ρ hρi j hj hj0
  obtain ⟨T, hT⟩ := exists_linearMap_lift j hjinj (P.toLinearMap.comp j) (fun v => by
    change P (j v) ∈ LinearMap.range j
    obtain ⟨K, hK⟩ := hρ.1 v
    apply mem_range_of_mem_closure_of_fixed π ρ μloc hπn hπc hρ j hj K
    · exact hQle (Q.starProjection_apply_mem _)
    · intro g hg
      rw [← hP, ← hj]
      exact congrArg (fun v => P (j v)) (hK ⟨g, hg⟩))
  have hTeq (g : M) (x : V) : T (ρ g x) = ρ g (T x) := by
    apply hjinj
    have aux (v : V) : j (T v) = P (j v) := hT v
    rw [aux, hj, hP, hj, aux]
  obtain ⟨c, hc⟩ := exists_eq_smul_of_commute ρ hρ hρi T hTeq
  have hscalar (v : V) : P (j v) = c • j v := by
    rw [← show j (T v) = P (j v) from hT v, hc, map_smul]
  by_cases hc0 : c = 0
  · left
    have hle : W ≤ P.ker := (LinearMap.range j).topologicalClosure_minimal
      (by rintro _ ⟨v, rfl⟩; change P (j v) = 0; rw [hscalar, hc0, zero_smul]) P.isClosed_ker
    apply (Submodule.eq_bot_iff Q).2
    intro x hx
    have h0 : P x = 0 := hle (hQle hx)
    exact (Q.starProjection_eq_self_iff.mpr hx).symm.trans h0
  · right
    apply le_antisymm hQle
    apply (LinearMap.range j).topologicalClosure_minimal _ hQc
    rintro _ ⟨v, rfl⟩
    have hp : P (j v) ∈ Q := Q.starProjection_apply_mem _
    rw [hscalar] at hp
    simpa only [smul_smul, inv_mul_cancel₀ hc0, one_smul] using Q.smul_mem c⁻¹ hp

private theorem isTraceClass_of_range {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (D : Submodule ℂ H) [FiniteDimensional ℂ D]
    (X : H →L[ℂ] H) (hX : ∀ x, X x ∈ D) : IsTraceClass X := by
  let : CompleteSpace D := FiniteDimensional.complete ℂ D
  let X₀ : H →L[ℂ] D := X.codRestrict D hX
  have hd : IsTraceClass (ContinuousLinearMap.id ℂ D) := isTraceClass_of_finiteDimensional _
  have h := isTraceClass_sandwich (ContinuousLinearMap.id ℂ D) D.subtypeL X₀ hd
  have heq : (D.subtypeL.comp (ContinuousLinearMap.id ℂ D)).comp X₀ = X := by
    ext1 x
    change (X₀ x : H) = X x
    rfl
  exact heq ▸ h

set_option maxHeartbeats 1000000 in
include μloc hπn hπc hρ hρi hj hj0 in
/-- The Hilbert integrated operator on the closure of an admissible occurrence has the
algebraic distribution character as its trace. -/
theorem trace_occurrenceClosure (f : SchwartzBruhat M) :
    letI : CompleteSpace W := (LinearMap.range j).isClosed_topologicalClosure.completeSpace_coe
    let X := integrate μloc σ (fun g x => hπn g x)
      (fun x => ((hπc (x : E)).subtype_mk _).aestronglyMeasurable) f
    IsTraceClass X ∧ operatorTrace X = Character.distribution μloc ρ hρ f := by
  intro X
  let : CompleteSpace W := (LinearMap.range j).isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨K, -, -, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance M {f} ⊤
  have hfK : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup := hKf f (by simp)
  have : Module.Finite ℂ (fixedVectors ρ K.toSubgroup) := hρ.2 K
  let V₀ := fixedVectors ρ K.toSubgroup
  let L : Module.End ℂ V := Hecke.integratedAction μloc ρ hρ.1 f
  have hL : LinearMap.range L ≤ V₀ := Hecke.integratedAction_range_le_fixedVectors μloc ρ hρ.1 hfK
  let J : V →ₗ[ℂ] W := j.codRestrict W fun v => (LinearMap.range j).le_topologicalClosure ⟨v, rfl⟩
  have hJi : Function.Injective J := fun x y h =>
    injective_of_isIrreducible π ρ hρi j hj hj0 (congrArg Subtype.val h)
  have hJ (g : M) (x : V) : J (ρ g x) = σ g (J x) := Subtype.ext (hj g x)
  have hσc (x : W) : Continuous fun g => σ g x := (hπc (x : E)).subtype_mk _
  have hf : Integrable (f : M → ℂ) μloc :=
    f.locallyConstant.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hX (x : W) : X x = ∫ g, f g • σ g x ∂μloc := by
    show integrate μloc σ _ _ f x = _
    simp only [integrate, hf, ↓reduceDIte]
    rfl
  have hXL (v : V) : X (J v) = J (L v) := by
    rw [hX]
    exact (map_integratedAction σ ρ μloc hσc hρ.1 J hJ f v).symm
  have hXV (x : W) : ∃ v ∈ V₀, J v = X x := by
    have hfix (g : M) (hg : g ∈ K) : σ g (X x) = X x :=
      integral_fixed σ μloc hσc f X hX K (fun k hk y => hfK.1 ⟨k, hk⟩ y) x g hg
    have hfix' (g : M) (hg : g ∈ K) : π g (X x : E) = (X x : E) :=
      congrArg Subtype.val (hfix g hg)
    obtain ⟨v, hv, eq⟩ := exists_fixed_preimage_of_mem_closure π ρ μloc hπn hπc hρ j hj
      (injective_of_isIrreducible π ρ hρi j hj hj0) K (X x : E) (X x).2 hfix'
    exact ⟨v, hv, Subtype.ext eq⟩
  let D := V₀.map J
  let : FiniteDimensional ℂ D := Module.Finite.map _ _
  have hXD (x : W) : X x ∈ D := by
    obtain ⟨v, hv, eq⟩ := hXV x
    exact ⟨v, hv, eq⟩
  have hTC : IsTraceClass X := isTraceClass_of_range D X hXD
  refine ⟨hTC, ?_⟩
  rw [Character.distribution_eq_subspace μloc ρ hρ f V₀ hL]
  exact operatorTrace_eq_trace_of_range X hTC J hJi V₀
    (FiniteRankEnd.onSubspace L V₀ hL) hXD (fun v => hXL v)

section Replacement

universe uA

/-- The character of a finite-place occurrence supplies a fixed trace replacement projection. -/
theorem exists_finite_trace_replacement {A : Type uA} [Group A]
    (act : A →* (E →L[ℂ] E)) (ι : M →* A)
    (hn : ∀ g x, ‖act g x‖ = ‖x‖) (hcont : ∀ x, Continuous fun g => act (ι g) x)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, act a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (μloc : Measure M) [μloc.IsHaarMeasure] (ρ : Representation ℂ M V)
    (hρ : IsAdmissible ρ) (hρi : ρ.IsIrreducible) (j : V →ₗ[ℂ] E)
    (hj : ∀ g x, j (ρ g x) = act (ι g) (j x)) (hj0 : j ≠ 0) :
    ∃ Q : E →L[ℂ] E, (∀ Y, (∀ g, Commute Y (act (ι g))) → Commute Q Y) ∧
      ∀ f : SchwartzBruhat M,
        ReplacesLocalTrace μloc (act.comp ι) (fun g => hn (ι g)) hcont Q f
          (Character.distribution μloc ρ hρ f) := by
  let τ := act.comp ι
  let Wloc := (LinearMap.range j).topologicalClosure
  let : CompleteSpace Wloc := (LinearMap.range j).isClosed_topologicalClosure.completeSpace_coe
  let hWloc := occurrence_closure_invariant τ ρ j hj
  let sigma := restrictAction τ Wloc hWloc
  have hnσ (g : M) (x : Wloc) : ‖sigma g x‖ = ‖x‖ := hn (ι g) x
  have hcσ (x : Wloc) : Continuous fun g => sigma g x := (hcont (x : E)).subtype_mk _
  have hσi : IsTopologicallyIrreducible sigma :=
    isTopologicallyIrreducible_occurrenceClosure τ ρ μloc (fun g => hn (ι g)) hcont hρ hρi j hj hj0
  let J : boundedIntertwiners sigma τ := ⟨Wloc.subtypeL, fun _ _ => rfl⟩
  let : Nontrivial Wloc := hσi.1
  have hJ : J.val ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : Wloc)
    intro h
    exact hx (Subtype.ext (congrArg (fun D : Wloc →L[ℂ] E => D x) h))
  have hspan : (Submodule.span ℂ {z : E | ∃ (T : boundedIntertwiners sigma τ) (x : Wloc),
      z = T.val x}).topologicalClosure = ⊤ :=
    span_boundedIntertwiners_eq_top act ι sigma hsplit hirr J hJ
  obtain ⟨Q, hQ, hTrace⟩ := exists_trace_replacement μloc τ (fun g => hn (ι g)) hcont sigma hnσ hcσ hσi hspan
  refine ⟨Q, hQ, fun f => ?_⟩
  obtain ⟨hTC, ht⟩ := trace_occurrenceClosure τ ρ μloc (fun g => hn (ι g)) hcont hρ hρi j hj hj0 f
  exact ht ▸ hTrace f hTC

end Replacement

end Langlands.TraceFormula.MultiPlace
