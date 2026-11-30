import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Analysis.OperatorTraceFiniteCompression

/-!
# The closure of an occurrence of an irreducible admissible representation

Let `σ` be a unitary action with continuous orbits of a locally profinite group `Gv` on a
Hilbert space `H`, and `j : V → H` a nonzero equivariant map from an irreducible admissible
representation `ρ`. The closure `W` of the range of `j` has no closed `σ`-invariant subspaces
other than `⊥` and `W` (`closureRange_irreducible`), and for a Schwartz–Bruhat function `f` the
compression to `W` of `∫ f(y) σ(y) dμ(y)` is trace class with trace the character of `ρ` at `f`
(`trace_compression_closureRange`).
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace

namespace Langlands.TraceFormula.L2Factorization

universe uG uH uV

variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] [SecondCountableTopology Gv]
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : Gv →* (H →L[ℂ] H)) (hσinner : ∀ y x x', inner ℂ (σ y x) (σ y x') = inner ℂ x x')
  (hσcont : ∀ x, Continuous fun y => σ y x)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)
  (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (j : V →ₗ[ℂ] H)
  (hj : ∀ y x, j (ρ y x) = σ y (j x)) (hj0 : j ≠ 0)
include hσinner hσcont hρ hirr hj hj0 in
/-- The closure of a nonzero occurrence of an irreducible admissible representation is
topologically irreducible. -/
theorem closureRange_irreducible :
    ∀ Q : Submodule ℂ H, Q ≤ (LinearMap.range j).topologicalClosure → IsClosed (Q : Set H) →
      (∀ g, ∀ x ∈ Q, σ g x ∈ Q) → Q = ⊥ ∨ Q = (LinearMap.range j).topologicalClosure := by
  intro Q hQW hQc hQinv
  let μ : Measure Gv := Measure.haar
  have hσnorm : ∀ y x, ‖σ y x‖ = ‖x‖ :=
    fun y => (LinearMap.norm_map_iff_inner_map_map (σ y)).2 (hσinner y)
  have hinj := injective_of_isIrreducible σ ρ hirr j hj hj0
  set W := (LinearMap.range j).topologicalClosure with hWdef
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace Q := hQc.completeSpace_coe
  have hPQ : ∀ y x, Q.starProjection (σ y x) = σ y (Q.starProjection x) := fun y x =>
    starProjection_commute σ hσinner Q y (hQinv y) (hQinv y⁻¹) x
  obtain ⟨Ψ, hΨ⟩ := exists_block_lift σ ρ μ hσinner hσnorm hσcont hρ j hj hinj j
    Q.starProjection (fun x => by
      obtain ⟨L, hL⟩ := hρ.1 x
      refine ⟨L, fun g hg => ?_⟩
      rw [← hPQ, ← hj]
      exact congrArg (fun z => Q.starProjection (j z)) (hL ⟨g, hg⟩))
  have hWQ : ∀ z, W.starProjection (Q.starProjection z) = Q.starProjection z := fun z =>
    Submodule.starProjection_eq_self_iff.mpr (hQW (Q.starProjection_apply_mem z))
  have hΨ' : ∀ x, j (Ψ x) = Q.starProjection (j x) := fun x => (hΨ x).trans (hWQ _)
  have hΨeq : ∀ y x, Ψ (ρ y x) = ρ y (Ψ x) :=
    lift_equivariant σ ρ j hj hinj ρ id Ψ (fun x => Q.starProjection (j x)) hΨ' (by
      intro y x
      change Q.starProjection (j (ρ y x)) = σ y (Q.starProjection (j x))
      rw [hj, hPQ])
  obtain ⟨c, hc⟩ := exists_eq_smul_of_commute ρ hρ hirr Ψ hΨeq
  have hPj : ∀ x, Q.starProjection (j x) = c • j x := by
    intro x
    rw [← hΨ', hc, map_smul]
  obtain ⟨x₀, hx₀⟩ : ∃ x, j x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hj0 (LinearMap.ext h)
  have hcc : c * c = c := by
    have h1 : Q.starProjection (Q.starProjection (j x₀)) = Q.starProjection (j x₀) :=
      Submodule.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem _)
    rw [hPj, map_smul, hPj, smul_smul] at h1
    exact smul_left_injective ℂ hx₀ h1
  have hc01 : c = 0 ∨ c = 1 := by
    rcases eq_or_ne c 0 with h | h
    · exact Or.inl h
    · right
      have := mul_left_cancel₀ h (hcc.trans (mul_one c).symm)
      exact this
  rcases hc01 with h0 | h1
  · left
    rw [eq_bot_iff]
    intro q hq
    have hle : W ≤ LinearMap.ker (Q.starProjection : H →ₗ[ℂ] H) := by
      refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
      rintro _ ⟨v, rfl⟩
      exact LinearMap.mem_ker.mpr (by rw [ContinuousLinearMap.coe_coe, hPj, h0, zero_smul])
    have h1 : Q.starProjection q = 0 := LinearMap.mem_ker.mp (hle (hQW hq))
    rw [Submodule.starProjection_eq_self_iff.mpr hq] at h1
    rw [h1]
    exact Submodule.zero_mem _
  · right
    apply le_antisymm hQW
    refine Submodule.topologicalClosure_minimal _ ?_ hQc
    rintro _ ⟨v, rfl⟩
    have := Q.starProjection_apply_mem (j v)
    rwa [hPj, h1, one_smul] at this

variable (μ : Measure Gv) [μ.IsHaarMeasure]

include hσinner hσcont hirr hj hj0 in
/-- The compression of an integrated test function to the closure of an occurrence is trace
class, with trace the character of the occurring representation. -/
theorem trace_compression_closureRange
    [CompleteSpace ((LinearMap.range j).topologicalClosure)] (f : SchwartzBruhat Gv)
    (X : H →L[ℂ] H) (hX : ∀ x, X x = ∫ y, f y • σ y x ∂μ) :
    IsTraceClass (((LinearMap.range j).topologicalClosure).orthogonalProjectionOnto ∘L X ∘L
        ((LinearMap.range j).topologicalClosure).subtypeL) ∧
      operatorTrace (((LinearMap.range j).topologicalClosure).orthogonalProjectionOnto ∘L X ∘L
        ((LinearMap.range j).topologicalClosure).subtypeL) =
        Character.distribution μ ρ hρ f := by
  classical
  have hσnorm : ∀ y x, ‖σ y x‖ = ‖x‖ :=
    fun y => (LinearMap.norm_map_iff_inner_map_map (σ y)).2 (hσinner y)
  have hinj := injective_of_isIrreducible σ ρ hirr j hj hj0
  set W := (LinearMap.range j).topologicalClosure with hWdef
  obtain ⟨K, -, -, hKf⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance Gv {f} ⊤
  have hfK : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup := hKf f (by simp)
  have : Module.Finite ℂ (fixedVectors ρ K.toSubgroup) := hρ.2 K
  let Hf : Module.End ℂ V := Hecke.integratedAction μ ρ hρ.1 f
  have hHK : LinearMap.range Hf ≤ fixedVectors ρ K.toSubgroup :=
    Hecke.integratedAction_range_le_fixedVectors μ ρ hρ.1 hfK
  let J : V →ₗ[ℂ] W :=
    j.codRestrict W fun v => (LinearMap.range j).le_topologicalClosure ⟨v, rfl⟩
  have hJ : Function.Injective J := fun a b h => hinj (congrArg Subtype.val h)
  let D : W →L[ℂ] W := W.orthogonalProjectionOnto ∘L X ∘L W.subtypeL
  have hXj : ∀ v, X (j v) = j (Hf v) := fun v => by
    rw [hX, map_integratedAction σ ρ μ hσcont hρ.1 j hj f v]
  have hrange : ∀ w, D w ∈ (fixedVectors ρ K.toSubgroup).map J := by
    intro w
    have hfix : ∀ k ∈ K, σ k (W.starProjection (X w)) = W.starProjection (X w) := by
      intro k hk
      rw [← starProjection_closureRange_commute σ ρ hσinner j hj,
        integral_fixed σ μ hσcont f X hX K (fun k hk y => hfK.1 ⟨k, hk⟩ y) w k hk]
    obtain ⟨v, hv, hjv⟩ := exists_fixed_preimage_of_mem_closure σ ρ μ hσnorm hσcont hρ j hj
      hinj K _ (W.starProjection_apply_mem _) hfix
    exact ⟨v, hv, Subtype.ext hjv⟩
  let L := FiniteRankEnd.onSubspace Hf (fixedVectors ρ K.toSubgroup) hHK
  have hact : ∀ v : fixedVectors ρ K.toSubgroup, D (J v) = J (L v) := by
    intro v
    apply Subtype.ext
    change W.starProjection (X (j v)) = j (Hf v)
    rw [hXj]
    exact Submodule.starProjection_eq_self_iff.mpr
      ((LinearMap.range j).le_topologicalClosure ⟨_, rfl⟩)
  let S : Submodule ℂ W := (fixedVectors ρ K.toSubgroup).map J
  have : FiniteDimensional ℂ S := Module.Finite.map _ _
  have : CompleteSpace S := FiniteDimensional.complete ℂ S
  have hD : IsTraceClass D := by
    have h := (traceClassIdeal S W).2.2.2.2 (ContinuousLinearMap.id ℂ S) S.subtypeL
      (S.orthogonalProjectionOnto ∘L D) (isTraceClass_of_finiteDimensional _)
    have heq : (S.subtypeL.comp (ContinuousLinearMap.id ℂ S)).comp
        (S.orthogonalProjectionOnto ∘L D) = D := by
      refine ContinuousLinearMap.ext fun w => ?_
      change ((S.orthogonalProjectionOnto (D w) : S) : W) = D w
      exact congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := S) ⟨D w, hrange w⟩)
    rwa [heq] at h
  refine ⟨hD, ?_⟩
  rw [operatorTrace_eq_trace_of_range D hD J hJ (fixedVectors ρ K.toSubgroup) L hrange hact,
    Character.distribution_eq_subspace μ ρ hρ f _ hHK]

end Langlands.TraceFormula.L2Factorization
