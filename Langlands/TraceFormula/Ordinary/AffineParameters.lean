import Langlands.TraceFormula.Ordinary.SpectralMeasurability
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Affine parameter maps for induction at a fixed radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar normed inner finite measurable borel

universe w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} (D : OutsideData C) (N : S.Levi)
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A parameter on the target classes with finitely many possible affine
expressions on each inducing axis. The chosen expression may vary even
among the constituents of a single induction. -/
structure AffineParameters where
  parameter : L.Rep N → V
  measurable : Measurable parameter
  size : ℕ
  chart : ∀ M (_ : M ≤ N), P.disc M → Fin (size + 1) → (↥(D.a M ⊓ (D.a N)ᗮ) →ᵃ[ℝ] V)
  injective : ∀ M h ρ i, Function.Injective (chart M h ρ i)
  occurs : ∀ M (h : M ≤ N) ρ ξ π, π ∈ P.constituents h ρ ξ →
    ∃ i, chart M h ρ i (D.parameter h ξ) = parameter π

namespace AffineParameters

variable {D N V} (A : D.AffineParameters N V) {M K : S.Levi}

/-- Invert a candidate chart on its image and use the neutral twist elsewhere. -/
def recover (h : M ≤ N) (ρ : P.disc M) (i : Fin (A.size + 1)) : L.Rep N → L.RelativeTwists h :=
  Function.extend (A.chart M h ρ i) (D.parameter h).symm (fun _ => 1) ∘ A.parameter

theorem measurable_recover (h : M ≤ N) (ρ : P.disc M) (i : Fin (A.size + 1)) :
    Measurable (A.recover h ρ i) := by
  have he := (A.chart M h ρ i).continuous_of_finiteDimensional.measurable.measurableEmbedding
    (A.injective M h ρ i)
  exact (he.measurable_extend (D.parameter h).symm.measurable measurable_const).comp A.measurable

omit [FiniteDimensional ℝ V] [BorelSpace V]

theorem recovers (h : M ≤ N) (ρ : P.disc M) (π : L.Rep N) (ξ : L.RelativeTwists h)
    (hπ : π ∈ P.constituents h ρ ξ) : ∃ i, A.recover h ρ i π = ξ := by
  obtain ⟨i,hi⟩ := A.occurs M h ρ ξ π hπ
  refine ⟨i, ?_⟩
  rw [recover, Function.comp_apply, ← hi, (A.injective M h ρ i).extend_apply,
    MeasurableEquiv.symm_apply_apply]

include A in
theorem finite_twists (h : M ≤ N) (ρ : P.disc M) (π : L.Rep N) :
    {ξ | π ∈ P.constituents h ρ ξ}.Finite := by
  apply (Set.finite_range (fun i => A.recover h ρ i π)).subset
  exact fun ξ hξ => A.recovers h ρ π ξ hξ

/-- A criterion for the list construction using only the forward
multiplicity function in addition to the affine parameters. -/
def lists (hm : ∀ M (h : M ≤ N) ρ, Measurable (fun x : L.Rep N × L.RelativeTwists h =>
    (P.constituents h ρ x.2).count x.1)) : P.TwistLists N where
  entry _ h ρ n := A.recover h ρ ⟨n % (A.size + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  measurable _ h ρ _ := A.measurable_recover h ρ _
  cover _ h ρ π ξ hπ := by
    obtain ⟨i,hi⟩ := A.recovers h ρ π ξ hπ
    refine ⟨i.val, ?_⟩
    rw [show (⟨i.val % (A.size + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (A.size + 1)) = i
      from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
    exact hi
  multiplicity := hm

omit [MeasurableSpace V] in
private theorem ae_range {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure X) [μ.IsAddHaarMeasure] (f : X →ᵃ[ℝ] V) (g : Y →ᵃ[ℝ] V) :
    ∀ᵐ x ∂μ, f x ∈ Set.range g → Set.range f ⊆ Set.range g := by
  let s := ((⊤ : AffineSubspace ℝ Y).map g).comap f
  have he (x : X) : x ∈ s ↔ f x ∈ Set.range g := by
    simp only [s, AffineSubspace.mem_comap, AffineSubspace.mem_map, AffineSubspace.mem_top,
      true_and, Set.mem_range]
  by_cases hs : s = ⊤
  · apply ae_of_all
    rintro _ _ _ ⟨x,rfl⟩
    exact (he x).mp (by rw [hs]; simp)
  · have hnull : ∀ᵐ x ∂μ, x ∉ s := by
      rw [ae_iff]
      simp only [not_not]
      exact Measure.addHaar_affineSubspace μ s hs
    exact hnull.mono fun x hx h => (hx ((he x).mpr h)).elim

theorem ae_inclusion (h : M ≤ N) (ρ : P.disc M) :
    ∀ᵐ ξ ∂P.axis h, ∀ K (k : K ≤ N) (σ : P.disc K) i j,
      A.chart M h ρ i (D.parameter h ξ) ∈ Set.range (A.chart K k σ j) →
        Set.range (A.chart M h ρ i) ⊆ Set.range (A.chart K k σ j) := by
  have := D.haar h
  have (K : S.Levi) := (P.countable K).to_subtype
  refine ae_all_iff.mpr fun K => ae_all_iff.mpr fun k => ae_all_iff.mpr fun σ =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  exact ae_of_ae_map (D.parameter h).measurable.aemeasurable
    (ae_range ((P.axis h).map (D.parameter h)) (A.chart M h ρ i) (A.chart K k σ j))

/-- The norm formula for orthogonal translation of a parameter of radius `t`. -/
def Radial : Prop :=
  ∀ M h ρ i x, ‖A.chart M h ρ i x‖ ^ 2 = t ^ 2 + ‖x‖ ^ 2

theorem same_origin (hr : A.Radial) {h : M ≤ N} {k : K ≤ N}
    {ρ : P.disc M} {σ : P.disc K} {i j}
    (hi : Set.range (A.chart M h ρ i) ⊆ Set.range (A.chart K k σ j)) :
    A.chart M h ρ i 0 = A.chart K k σ j 0 := by
  obtain ⟨y,hy⟩ := hi (Set.mem_range_self 0)
  have he := hr K k σ j y
  rw [hy, hr, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at he
  have hy0 : ‖y‖ ^ 2 = 0 := by linarith
  have : y = 0 := norm_eq_zero.mp (by nlinarith)
  subst y
  exact hy.symm

/-- At almost every twist each occurrence on the chosen branch admits
compatible charts, including occurrences in another inducing family. -/
theorem ae_occurrence (hr : A.Radial) (h : M ≤ N) (ρ : P.disc M) :
    ∀ᵐ ξ ∂P.axis h, ∀ x : P.Occurrence N (P.branch h ρ ξ), ∃ i j,
      let f := A.chart M h ρ i
      let g := A.chart x.source x.le x.rho j
      f (D.parameter h ξ) = g (D.parameter x.le x.twist) ∧
        Set.range f ⊆ Set.range g ∧ f 0 = g 0 := by
  filter_upwards [A.ae_inclusion h ρ, P.regular h ρ] with ξ hξ hb
  intro x
  obtain ⟨i,hi⟩ := A.occurs M h ρ ξ (P.branch h ρ ξ) (by simp [hb])
  obtain ⟨j,hj⟩ := A.occurs x.source x.le x.rho x.twist (P.branch h ρ ξ)
    (Multiset.count_pos.mp (Fin.pos x.copy))
  have he := hi.trans hj.symm
  have hs := hξ x.source x.le x.rho i j ⟨_,he.symm⟩
  exact ⟨i,j,he,hs,A.same_origin hr hs⟩

end AffineParameters
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.OutsideData
