import Langlands.TraceFormula.Ordinary.FiniteTermLabels

/-! # Uniform bounds for the central translates of spectral slices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open CentralFibre TwistedDiscrete TwistedDiscrete.SelectedTrace

universe u v w r

namespace TraceFamily

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {s : Set (UnitaryClass.{u,v} H)} {I : Type r}
    (D : TraceFamily.{u,v,w} H) (dg : Measure H)
    [IsFiniteMeasureOnCompacts dg] [Measure.IsMulLeftInvariant dg]
    (f : C_c(H, ℂ)) (S : SpectralSlices s I) {Z : Subgroup H}

private theorem slice_summable {X : Type*} {U : Set X} (C : I → Set X)
    (hs : ∀ i, C i ⊆ U) (hu : ∀ {i j x}, x ∈ C i → x ∈ C j → i = j)
    (a : X → ℂ) (ha : Summable (fun x : U => ‖a x.val‖)) :
    Summable (fun i : I => ∑' x : C i, ‖a x.val‖) := by
  let e : (Σ i, C i) → U := fun j => ⟨j.2.val, hs j.1 j.2.property⟩
  have hi : Function.Injective e := by
    rintro ⟨i, π, hπ⟩ ⟨j, τ, hτ⟩ h
    have eq : π = τ := congrArg Subtype.val h
    subst τ
    cases hu hπ hτ
    rfl
  let b (j : Σ i, C i) := ‖a j.2.val‖
  have hb := ha.comp_injective hi
  exact ((summable_sigma_of_nonneg (f := b) fun j => norm_nonneg (a j.2.val)).mp hb).2

private theorem norm_character_sum {J : Type*} (a : J → ℂ) (χ : J → Circle)
    (ha : Summable a) :
    ‖∑' j, (χ j : ℂ)⁻¹ * a j‖ ≤ ∑' j, ‖a j‖ := by
  have hn (j : J) : ‖(χ j : ℂ)⁻¹ * a j‖ = ‖a j‖ := by simp
  have hsum : Summable (fun j => ‖(χ j : ℂ)⁻¹ * a j‖) := by
    simp only [hn]
    exact ha.norm
  exact (norm_tsum_le_tsum_norm hsum).trans_eq (tsum_congr hn)

private theorem norm_translate (he : D.Estimated s dg f) (hZ : Z ≤ Subgroup.center H) (z : Z) :
    ‖D.trace s dg (CentralLift.translate z f)‖ ≤
      ∑' π : D.support s, ‖D.coefficient π * π.val.character dg f‖ := by
  rw [D.trace_translate s dg f hZ he z]
  exact norm_character_sum (fun π : D.support s => D.coefficient π * π.val.character dg f)
    (fun π => π.val.centralCharacter hZ z) (D.expansion_support s dg f he).summable

/-- The sum of the absolute character contributions in a slice before central projection. -/
def sliceMass (i : I) : ℝ :=
  ∑' π : D.support (S.classes i), ‖D.coefficient π * π.val.character dg f‖

/-- A disjoint family of slices has a common summable bound over all central translates.
No coverage assumption is needed. -/
theorem slice_majorant (he : D.Estimated s dg f) (hZ : Z ≤ Subgroup.center H) :
    Summable (D.sliceMass dg f S) ∧ ∀ i (z : Z),
      ‖D.trace (S.classes i) dg (CentralLift.translate z f)‖ ≤ D.sliceMass dg f S i := by
  let a (π : UnitaryClass.{u,v} H) := D.coefficient π * π.character dg f
  let R := S.restrict (fun π => D.coefficient π ≠ 0)
  exact ⟨slice_summable R.classes R.subset R.unique a (D.expansion_support s dg f he).summable.norm,
    fun i z => D.norm_translate dg f (D.estimated_mono dg f he (S.subset i)) hZ z⟩

end TraceFamily

namespace DiscreteComponent

attribute [local instance] haar measurable borel prob quotientMeasurable
  CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : DiscreteComponent.{w} F G) (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F)) (t : ℝ) (i : D.data.family.ι)

local notation "T" => D.data.family.term i
local notation "S" => D.data.slices L V t

/-- Quotient integrability and a uniform summable bound for a single term, including
its labels where the total coefficient vanishes. -/
theorem term_slice_majorant
    (hp : (T).FiniteProfiles D.data.induction.hG (D.data.atRadius t) D.A.D)
    (g : D.A.D.normOne) :
    (∀ a, Integrable (fun q : LeftQuotient D.A.principal =>
      (T).trace ((S).classes a) D.dg (CentralLift.translate q.out g.val) *
        (D.A.onKernel q.out : ℂ)) D.dq) ∧
    ∃ M : D.data.LabelFibre L V t → ℝ, Summable M ∧ ∀ a (z : kernel D.A.Z),
      ‖(T).trace ((S).classes a) D.dg (CentralLift.translate z g.val)‖ ≤ M a := by
  let P : TraceFamily.{0,0,0} (normOneSubgroup F G) :=
    { «ι» := Unit, term := fun _ => T, weight := fun _ => 1 }
  have he : P.Estimated (D.data.atRadius t) D.dg g.val :=
    fun _ => hasTranslateEstimate_of_finite _ _ _ _
      (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport)
      ((T).finite_translateSpace D.data.induction.hG (D.data.atRadius t) D.A.D hp g)
  have eq (a : D.data.LabelFibre L V t) (k : C_c(normOneSubgroup F G, ℂ)) :
      P.trace ((S).classes a) D.dg k = (T).trace ((S).classes a) D.dg k := by
    change (∑ _ : Unit, (1 : ℂ) * (T).trace ((S).classes a) D.dg k) = _
    rw [Fintype.sum_unique, one_mul]
  constructor
  · intro a
    simpa only [eq] using (P.projected_expansion ((S).classes a) D.A.principal D.A.onKernel
      D.dg g.val D.dq D.A.central_kernel (fun _ => D.trivialOn i) D.right
      D.A.continuous_onKernel D.automorphic (P.estimated_mono D.dg g.val he ((S).subset a))).1
  · obtain ⟨hs, hb⟩ := P.slice_majorant D.dg g.val S he D.A.central_kernel
    exact ⟨_, hs, fun a z => by rw [← eq]; exact hb a z⟩

end DiscreteComponent
end Langlands.TraceFormula.Ordinary
