import Langlands.TraceFormula.Ordinary.LocalTrace.MatrixChamberTrace
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoChamberLift

/-! # Lifting the two-place operator trace to the diagonal Levi of SL₂ -/

noncomputable section
set_option autoImplicit false

open Langlands.GMFamily Langlands.Plancherel MeasureTheory Matrix Filter
open scoped ContDiff Topology Kronecker Matrix.Norms.Elementwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace

open WeightedCharacter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- A normalized operator family on each orbit together with a smooth test matrix
supported on finitely many orbits. Basis indices may depend on the orbit. -/
structure MatrixSpectrum (R : Finset E) (a : Submodule ℝ E) (T J : Type*) [Fintype J]
    (m : T → Type*) [∀ τ, Fintype (m τ)] [∀ τ, DecidableEq (m τ)] where
  family : ∀ p : T × (J → Circle), MatrixChamber R a (m p.1)
  test : ∀ p : T × (J → Circle), Matrix (m p.1) (m p.1) ℂ
  labels : Finset T
  smooth : ∀ τ S, S ∈ parabolics R a → ∀ x : J → ℝ,
    ContDiffAt (F := Matrix (m τ) (m τ) ℂ) ℝ ∞ (fun p : (J → ℝ) × StrongDual ℝ a =>
      (family (τ, finiteTorusExp p.1)).op S p.2) (x, 0)
  smooth_test : ∀ τ, ContDiff (F := Matrix (m τ) (m τ) ℂ) ℝ ∞ (fun x : J → ℝ => test (τ, finiteTorusExp x))
  outside : ∀ τ ∉ labels, ∀ z, test (τ, z) = 0

namespace MatrixSpectrum

variable {T J : Type*} [Fintype J] {m n : T → Type*}
  [∀ τ, Fintype (m τ)] [∀ τ, DecidableEq (m τ)]
  [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
  (c : MatrixSpectrum R a T J m) (d : MatrixSpectrum R a T J n)

private def trProd (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (MatrixChamber.traceAgainst A).restrictScalars ℝ
      map_add' := by
        intro A B
        ext X
        change (X * (A + B)).trace = (X * A).trace + (X * B).trace
        rw [mul_add, trace_add]
      map_smul' := by
        intro t A
        ext X
        change (X * (t • A)).trace = t • (X * A).trace
        rw [mul_smul_comm, trace_smul] }

/-- Ordinary and weighted chamber traces obtained from the operator data. -/
def traces : ChamberSpectrum R a T J where
  trace p := (c.family p).tested (c.test p)
  labels := c.labels
  smooth τ S hS x := by
    exact (trProd (m τ)).isBoundedBilinearMap.contDiff.comp₂_contDiffAt
      ((c.smooth_test τ).comp contDiff_fst).contDiffAt (c.smooth τ S hS x)
  outside τ h z S _ := by
    apply Eventually.of_forall
    intro Λ
    simp only [MatrixChamber.tested, c.outside τ h z, mul_zero, trace_zero]

/-- Trace of the joint operator weight against the product test at two parameters. -/
def kernel (p q : T × (J → Circle)) : ℂ :=
  (((c.family p).tensor (d.family q)).operatorWeight * (c.test p ⊗ₖ d.test q)).trace

theorem hasWeight_kernel (hR : IsRootSet R) (ha : IsLeviSpace R a) (p q : T × (J → Circle)) :
    HasWeight R a (familyMul a (c.traces.trace p).chamber (d.traces.trace q).chamber)
      (c.kernel d p q) :=
  (c.family p).hasWeight_tensor (d.family q) hR ha (c.test p) (d.test q)

theorem weighted_pair (hR : IsRootSet R) (ha : IsLeviSpace R a) (p q : T × (J → Circle)) :
    ((c.traces.trace p).pair (d.traces.trace q)).weighted = c.kernel d p q :=
  (LeviWeights.hasWeight_iff hR ha ((c.traces.trace p).pair (d.traces.trace q)).germ _).mp
    (c.hasWeight_kernel d hR ha p q)

end MatrixSpectrum

namespace SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F)

section Synthesis

variable {Z : Subgroup (normOne F)} {ζ : π.central Z →* Circle}
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

local notation "η" => (ζ.comp (π.includeCentral Z))
local notation "T" => (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)))
local notation "P" => (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))

variable {m n : CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) → Type*}
  [∀ τ, Fintype (m τ)] [∀ τ, DecidableEq (m τ)]
  [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
  (hR : IsRootSet R) (ha : IsLeviSpace R a) (hr : Module.finrank ℝ (relativeSpace R a) = 1)
  (c : MatrixSpectrum R a (CompactTorus.Param Z (ζ.comp (π.includeCentral Z))) Unit m) (d : MatrixSpectrum R a (CompactTorus.Param Z (ζ.comp (π.includeCentral Z))) Unit n)

/-- The full two-variable character image is the trace of the joint weight. -/
theorem eval_matrixLift (p q : P) :
    (π.chamberLift ν hR ha hr c.traces d.traces).eval (π.transform ζ μ)
      (π.characters Z η p) (π.characters Z η q) = c.kernel d p q := by
  rw [π.eval_chamberLift, c.weighted_pair d hR ha]

include μ in
theorem sumOrbital_eq_matrixLift [μ.WeaklyRegular] (hZ : IsClosed (Z : Set (normOne F)))
    (hζ : Continuous ζ) (s : TensorSum (π.Schwartz ζ))
    (hs : ∀ p q : P, s.eval (π.transform ζ μ) (π.characters Z η p) (π.characters Z η q) =
      c.kernel d p q) :
    π.sumOrbital s = π.sumOrbital (π.chamberLift ν hR ha hr c.traces d.traces) := by
  apply π.sumOrbital_eq_chamberLift ν μ hR ha hr c.traces d.traces hZ hζ s
  intro p q
  rw [hs]
  exact c.hasWeight_kernel d hR ha p q

end Synthesis

section Correction
variable {ζ : π.central ⊥ →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  [MeasurableSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [BorelSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [MeasurableSpace (diagonal F ⧸ π.central ⊥)] [BorelSpace (diagonal F ⧸ π.central ⊥)]
  (μ : Measure (normOne F ⧸ (⊥ : Subgroup (normOne F)))) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.WeaklyRegular]
  [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]
  (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  [MeasurableSpace (CompactTorus.Param (⊥ : Subgroup (normOne F))
    (ζ.comp (π.includeCentral ⊥)) × (Unit → Circle))]
  [BorelSpace (CompactTorus.Param (⊥ : Subgroup (normOne F))
    (ζ.comp (π.includeCentral ⊥)) × (Unit → Circle))]

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "T" => (CompactTorus.Param (⊥ : Subgroup (normOne F)) (ζ.comp (π.includeCentral ⊥)))
local notation "A" => (ENNReal.ofReal π.step⁻¹ • (volume : Measure ℝ))

variable {m n : CompactTorus.Param (⊥ : Subgroup (normOne F)) (ζ.comp (π.includeCentral ⊥)) → Type*}
  [∀ τ, Fintype (m τ)] [∀ τ, DecidableEq (m τ)]
  [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]

/-- Conditional trace identity with the proper spectral term given by the operator trace. -/
theorem corrected_trace_matrixLift (hζ : Continuous ζ)
    (dg : Measure G) (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (dq : Measure (G ⧸ diagonal F)) (δ : ℝ) (f₁ f₂ : G → ℂ)
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hG : volumeDistribution F dg dt dq δ f₁ f₂ = volumeGeometricSide F A dg dt dq f₁ f₂)
    (hv : Integrable (volumeOrbital F A dq f₁ f₂) dt)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hr : Module.finrank ℝ (relativeSpace R a) = 1)
    (c : MatrixSpectrum R a T Unit m) (d : MatrixSpectrum R a T Unit n)
    (disc : ℂ)
    (hS : volumeDistribution F dg dt dq δ f₁ f₂ = disc -
      1 / 2 * ∫ p, c.kernel d p p ∂LatticeTorus.orbitMeasure T ν) :
    let s := π.chamberLift ν hR ha hr c.traces d.traces
    Integrable (π.correctedOrbital s dq f₁ f₂) dt ∧
    Integrable (fun p => c.kernel d p p) (LatticeTorus.orbitMeasure T ν) ∧
    π.correctedCharacter s μ (fun p => c.kernel d p p) = 0 ∧
    ellipticTerm F dg f₁ f₂ -
      1 / 2 * (∫ γ in regularDiagonal F, π.correctedOrbital s dq f₁ f₂ γ ∂dt) = disc :=
  π.corrected_trace_chamberLift μ ν hζ dg dt dq δ f₁ f₂ ht hG hv hR ha hr c.traces d.traces
    (fun p => c.kernel d p p) (fun p => c.hasWeight_kernel d hR ha p p) disc hS

end Correction

end SLTwo.Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace
