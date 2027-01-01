import Langlands.TraceFormula.Ordinary.LocalTrace.LatticeL2Fourier
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalHaar

/-! # Fourier pairing on the diagonal torus of SL₂ for functions in `L¹ ∩ L²` -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (π : Uniformizer F)
  [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

local notation "N" => (Unit → ℤ)
local notation "P" => (PontryaginDual (normOne F) × (Unit → Circle))

/-- The Fourier transform in compact-character and unitary-twist coordinates. -/
def diagonalFourier (f : diagonal F → ℂ) (p : P) : ℂ :=
  ∫ t, f t * (π.twist p.1 p.2 t : ℂ) ∂dt

section Slices

variable [MeasurableSpace (normOne F)] [BorelSpace (normOne F)]
  (μ : Measure (normOne F)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

include ht in
/-- Normalized diagonal Haar measure as the sum of the compact order slices. -/
theorem diagonalHaar_eq_sum : dt = Measure.sum fun n : N => μ.map (π.point (n ())) := by
  let Z : Subgroup (normOne F) := ⊥
  let : MeasurableSpace (normOne F ⧸ Z) := borel _
  have : BorelSpace (normOne F ⧸ Z) := ⟨rfl⟩
  let : MeasurableSpace (diagonal F ⧸ π.central Z) := borel _
  have : BorelSpace (diagonal F ⧸ π.central Z) := ⟨rfl⟩
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  let j := QuotientGroup.mk' Z
  have hj : Measurable j := QuotientGroup.continuous_mk.measurable
  have : IsProbabilityMeasure (μ.map j) := (Measure.isProbabilityMeasure_map_iff hj.aemeasurable).mpr
    inferInstance
  have : (μ.map j).IsMulLeftInvariant :=
    isMulLeftInvariant_map j.toMulHom hj (QuotientGroup.mk_surjective (s := Z))
  have hi : Measurable π.trivialQuotient.symm := π.trivialQuotient.symm.continuous.measurable
  rw [← π.torusHaar_eq (μ.map j) dt ht, torusHaar, diagonalMeasure, Measure.map_sum hi.aemeasurable]
  congr 1
  funext n
  have hm := (π.continuous_classPoint Z n).measurable
  rw [Measure.map_map hi hm, Measure.map_map (hi.comp hm) hj]
  congr 1
  funext u
  change π.trivialQuotient.symm (π.classPoint Z n (QuotientGroup.mk u)) = _
  rw [π.classPoint_mk]
  exact π.trivialQuotient.symm_apply_apply _

include ht in
theorem hasSum_integral_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : diagonal F → E} (hf : Integrable f dt) :
    HasSum (fun n : N => ∫ u, f (π.point (n ()) u) ∂μ) (∫ t, f t ∂dt) := by
  rw [π.diagonalHaar_eq_sum dt ht μ] at hf ⊢
  refine (hasSum_integral_measure hf).congr_fun fun n => ?_
  exact (integral_map (π.continuous_point (n ())).measurable.aemeasurable
    (hf.mono_measure (Measure.le_sum _ n)).aestronglyMeasurable).symm

include ht in
theorem memLp_point {f : diagonal F → ℂ} {p : ℝ≥0∞} (hf : MemLp f p dt) (n : N) :
    MemLp (fun u => f (π.point (n ()) u)) p μ := by
  rw [π.diagonalHaar_eq_sum dt ht μ] at hf
  have h := hf.mono_measure (Measure.le_sum _ n)
  exact (memLp_map_measure_iff h.aestronglyMeasurable
    (π.continuous_point (n ())).measurable.aemeasurable).mp h

include ht in
theorem diagonalFourier_eq_transform {f : diagonal F → ℂ} (hf : Integrable f dt) (p : P) :
    π.diagonalFourier dt f p = LatticeL2.transform μ (fun n : N => f ∘ π.point (n ())) p.1 p.2 := by
  have hi : Integrable (fun t => f t * (π.twist p.1 p.2 t : ℂ)) dt :=
    hf.mul_bdd (continuous_induced_dom.comp (π.twist p.1 p.2).continuous).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun t => (Circle.norm_coe _).le)
  rw [diagonalFourier, ← (π.hasSum_integral_point dt ht μ hi).tsum_eq,
    LatticeL2.transform, LatticeFourier.series]
  refine tsum_congr fun n => ?_
  simp only [π.twist_fourier, ← mul_assoc, integral_mul_const, CompactTorus.coefficient,
    Function.comp_apply]

end Slices

variable [MeasurableSpace (PontryaginDual (normOne F) × (Unit → Circle))]
  [BorelSpace (PontryaginDual (normOne F) × (Unit → Circle))]
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

set_option maxHeartbeats 450000 in
include ht in
/-- Parseval on the full diagonal torus with absolute convergence on the character side. -/
theorem integral_diagonalFourier_pair {f g : diagonal F → ℂ} (hf : Integrable f dt)
    (hg : Integrable g dt) (hf₂ : MemLp f 2 dt) (hg₂ : MemLp g 2 dt) :
    Integrable (fun p => π.diagonalFourier dt f p * conj (π.diagonalFourier dt g p))
      (LatticeTorus.orbitMeasure (PontryaginDual (normOne F)) ν) ∧
    (∫ p, π.diagonalFourier dt f p * conj (π.diagonalFourier dt g p)
      ∂LatticeTorus.orbitMeasure (PontryaginDual (normOne F)) ν) = ∫ t, f t * conj (g t) ∂dt := by
  let : MeasurableSpace (normOne F) := borel _
  have : BorelSpace (normOne F) := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts (normOne F) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have hi : Integrable (fun t => f t * conj (g t)) dt := hf₂.integrable_mul hg₂.star
  have h := LatticeL2.integral_density μ (f := fun n : N => f ∘ π.point (n ()))
    (g := fun n : N => g ∘ π.point (n ()))
    (π.memLp_point dt ht μ hf₂) (π.memLp_point dt ht μ hg₂)
    (π.hasSum_integral_point dt ht μ hf.norm).summable
    (π.hasSum_integral_point dt ht μ hg.norm).summable
    (π.hasSum_integral_point dt ht μ (hf₂.integrable_norm_pow (by decide))).summable
    (π.hasSum_integral_point dt ht μ (hg₂.integrable_norm_pow (by decide))).summable ν
  simp_rw [π.diagonalFourier_eq_transform dt ht μ hf, π.diagonalFourier_eq_transform dt ht μ hg]
  exact ⟨h.1, h.2.trans (π.hasSum_integral_point dt ht μ hi).tsum_eq⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
