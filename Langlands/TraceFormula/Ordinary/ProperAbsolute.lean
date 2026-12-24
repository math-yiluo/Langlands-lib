import Langlands.TraceFormula.Ordinary.MeasuredGLTwoComparison
import Langlands.TraceFormula.TwistedDiscrete.LabelTraceBound

/-! # Summable absolute integrals for proper frequencies -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported FourierTransform SchwartzMap
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.NormalizedDiscrete
open TwistedDiscrete.SelectedTrace

universe u w

variable {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]

private theorem absolute_product (b : HeightProfile A) {I : Type*} (r : I → ℂ) (hr : Summable r) :
    AbsoluteTraces (fun j p => 𝓕 b.val p * r j) := by
  refine ⟨fun j => (𝓕 b.val).integrable.mul_const (r j), ?_⟩
  simp_rw [norm_mul, integral_mul_const]
  exact hr.norm.mul_left _

private theorem integral_product (b : HeightProfile A) {I : Type*}
    (u : I → A → ℂ) (r : I → ℂ) (he : ∀ i p, u i p = 𝓕 b.val p * r i) :
    Integrable (fun p => ∑' i, u i p) ∧ (∫ p, ∑' i, u i p) = ∑' i, ∫ p, u i p := by
  simp_rw [he, tsum_mul_left]
  refine ⟨(𝓕 b.val).integrable.mul_const _, ?_⟩
  simp_rw [integral_mul_const, tsum_mul_left]

namespace DiscreteData

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : DiscreteData.{w} F G) (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F)) (e : RealCharacterDual F G ≃L[ℝ] A)
    (b : HeightProfile A) (t : ℝ) (i : D.Pair)

local notation "N" => normOneSubgroup F G
local notation "T" => D.terms.properTerm i
local notation "S" => D.slices L V t
local notation "dn" => ordinaryDatum.fibreHaar D.induction.hG e

/-- The unweighted normalized proper trace, indexed by label and frequency. -/
def properBlockTrace (k : C_c(N, ℂ)) (a : D.LabelFibre L V t) (p : A) : ℂ :=
  operatorTrace ((piDisc a.val L.L V (untwistedDatum D.induction.hG e)
    (D.terms.full Measure.haar) (b.integrable_extend D.induction.hG e k) p).proper i)

variable (B : TestCompacts F G)
    (hp : (D.terms.properTerm i).FiniteProfiles D.induction.hG (D.atRadius t) B)
    (g : B.normOne) {Z : Subgroup (normOneSubgroup F G)}
    (hZ : Z ≤ Subgroup.center (normOneSubgroup F G)) (z : Z)

local notation "k₀" => CentralLift.translate z g.val

include hp hZ in
theorem properBlockTrace_spec :
    AbsoluteTraces (D.properBlockTrace L V e b t i k₀) ∧
    ∀ a p, D.properBlockTrace L V e b t i k₀ a p =
      𝓕 b.val p * (T).trace ((S).classes a) dn k₀ := by
  let P : TraceFamily.{0,0,0} N :=
    { «ι» := Unit, term := fun _ => T, weight := fun _ => 1 }
  have he : P.Estimated (D.atRadius t) dn g.val :=
    fun _ => hasTranslateEstimate_of_finite _ _ _ _
      (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport)
      ((T).finite_translateSpace D.induction.hG (D.atRadius t) B hp g)
  have ht := P.estimated_translate _ dn g.val he hZ z
  have eq (a : D.LabelFibre L V t) (p : A) : D.properBlockTrace L V e b t i k₀ a p =
      𝓕 b.val p * (T).trace ((S).classes a) dn k₀ :=
    (D.terms.heightProper_of_traceClass L.L V a.val e b k₀ i
      (P.traceClass _ dn k₀ (P.estimated_mono dn k₀ ht ((S).subset a)) ()) p).2
  refine ⟨?_, eq⟩
  have hs := (P.translated_slices dn g.val S he hZ z).summable
  have h (s : Set (UnitaryClass.{0,0} N)) : P.trace s dn k₀ = (T).trace s dn k₀ := by
    change (∑ _ : Unit, (1 : ℂ) * (T).trace s dn k₀) = _
    rw [Fintype.sum_unique, one_mul]
  simp only [h] at hs
  rw [show D.properBlockTrace L V e b t i k₀ =
    fun a p => 𝓕 b.val p * (T).trace ((S).classes a) dn k₀ from funext fun a => funext (eq a)]
  exact absolute_product b _ hs

end DiscreteData

namespace MeasuredGLTwo

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)
    (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)
    (L : AdelicLevels ℚ GLTwo.G) (V : Finset (Langlands.Global.FinitePlace ℚ))
    (b : HeightProfile (EuclideanSpace ℝ (Fin n))) (t : ℝ)
    (B : TestCompacts ℚ GLTwo.G) (hK : standardCompacts.K = B.K) (g : B.normOne)
    {Z : Subgroup (normOneSubgroup ℚ GLTwo.G)}
    (hZ : Z ≤ Subgroup.center (normOneSubgroup ℚ GLTwo.G)) (z : Z)

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame
local notation "k₀" => CentralLift.translate z g.val

include hZ hK

theorem absolute_exchange : AbsoluteTraces ((D₀).properBlockTrace L V e b t j₀ k₀) :=
  ((D₀).properBlockTrace_spec L V e b t j₀ B
    (proper_finiteProfiles hF e hA hC frame B hK _ j₀) g hZ z).1

theorem absolute_properFrequency : AbsoluteTraces (fun a : (D₀).LabelFibre L V t =>
    (D₀).terms.properFrequency L.L V a.val e b k₀) := by
  have h := absolute_exchange hF e hA hC frame L V b t B hK g hZ z
  have eq (a : (D₀).LabelFibre L V t) :
      (D₀).terms.properFrequency L.L V a.val e b k₀ =
      fun p => (1 / 4 : ℂ) * (D₀).properBlockTrace L V e b t j₀ k₀ a p := by
    funext p
    unfold AtZero.properFrequency
    rw [proper_sum hF e hA hC frame]
    rfl
  simp_rw [eq]
  refine ⟨fun a => (h.1 a).const_mul _, ?_⟩
  simp_rw [norm_mul, integral_const_mul]
  exact h.2.mul_left _

/-- Sum the proper traces before integrating even for a label type without
a countability instance. All labels have the same Fourier factor. -/
theorem integral_tsum_properFrequency :
    Integrable (fun p => ∑' a : (D₀).LabelFibre L V t,
      (D₀).terms.properFrequency L.L V a.val e b k₀ p) ∧
    (∫ p, ∑' a : (D₀).LabelFibre L V t,
      (D₀).terms.properFrequency L.L V a.val e b k₀ p) =
      normalizedExchangeRadius hF e hA hC frame L V b t k₀ := by
  let r (a : (D₀).LabelFibre L V t) := ((D₀).terms.properTerm j₀).trace
    (((D₀).slices L V t).classes a) (ordinaryDatum.fibreHaar (borels hF).D.hG e) k₀
  have h := ((D₀).properBlockTrace_spec L V e b t j₀ B
    (proper_finiteProfiles hF e hA hC frame B hK _ j₀) g hZ z).2
  refine integral_product b (fun a : (D₀).LabelFibre L V t =>
    (D₀).terms.properFrequency L.L V a.val e b k₀) (fun a => 1 / 4 * r a) ?_
  intro a p
  unfold AtZero.properFrequency
  rw [proper_sum hF e hA hC frame]
  exact (congrArg ((1 / 4 : ℂ) * ·) (h a p)).trans (mul_left_comm _ _ _)

end MeasuredGLTwo
end Langlands.TraceFormula.Ordinary
