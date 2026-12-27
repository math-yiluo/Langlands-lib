import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalHaar
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalDescent

/-! # Finite sums of products on the two copies of the diagonal Levi -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace

/-- A presentation of a finite sum of tests `f ⊗ conjugate(g)`. -/
structure TensorSum (T : Type*) where
  size : ℕ
  left : Fin size → T
  right : Fin size → T

namespace TensorSum

variable {T X Y : Type*} [AddCommGroup T] [Module ℂ T]

/-- Evaluate the two factors separately and conjugate the second factor. -/
def eval (s : TensorSum T) (A : T →ₗ[ℂ] (X → ℂ)) (x y : X) : ℂ :=
  ∑ i, A (s.left i) x * conj (A (s.right i) y)

private def first (s : TensorSum T) (B : T →ₗ[ℂ] (Y → ℂ)) (y : Y) : T :=
  ∑ i, conj (B (s.right i) y) • s.left i

private def second (s : TensorSum T) (A : T →ₗ[ℂ] (X → ℂ)) (x : X) : T :=
  ∑ i, conj (A (s.left i) x) • s.right i

private theorem eval_first (s : TensorSum T) (A : T →ₗ[ℂ] (X → ℂ))
    (B : T →ₗ[ℂ] (Y → ℂ)) (x : X) (y : Y) :
    A (s.first B y) x = conj (B (s.second A x) y) := by
  simp only [first, second, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem eval_eq_first (s : TensorSum T) (A : T →ₗ[ℂ] (X → ℂ)) (x y : X) :
    s.eval A x y = A (s.first A y) x := by
  simp only [eval, first, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- The full two-variable image under any injective transform determines every other image. -/
theorem eval_congr {s t : TensorSum T} {A : T →ₗ[ℂ] (X → ℂ)}
    (hA : Function.Injective A) (h : s.eval A = t.eval A) (B : T →ₗ[ℂ] (Y → ℂ)) :
    s.eval B = t.eval B := by
  have he (x : X) : s.second A x = t.second A x := by
    apply hA
    funext y
    apply (starRingEnd ℂ).injective
    rw [← s.eval_first, ← t.eval_first, ← s.eval_eq_first, ← t.eval_eq_first, h]
  have hf (y : Y) : s.first B y = t.first B y := by
    apply hA
    funext x
    rw [s.eval_first, t.eval_first, he]
  funext x y
  rw [s.eval_eq_first, t.eval_eq_first, hf]

end TensorSum

namespace SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F) {Z : Subgroup (normOne F)}
  {ζ : π.central Z →* Circle} (s : TensorSum (π.Schwartz ζ))
  [MeasurableSpace (normOne F ⧸ Z)] [BorelSpace (normOne F ⧸ Z)]
  [MeasurableSpace (diagonal F ⧸ π.central Z)] [BorelSpace (diagonal F ⧸ π.central Z)]
  (μ : Measure (normOne F ⧸ Z)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

local notation "η" => (ζ.comp (π.includeCentral Z))

/-- Diagonal evaluation of the test on the group. -/
def sumOrbital (x : diagonal F) : ℂ := s.eval CentralSchwartz.toFunLinear x x

/-- The two-variable character image restricted to the diagonal of the torus parameters. -/
def sumSpectral (p : CompactTorus.Param Z η × (Unit → Circle)) : ℂ :=
  s.eval (π.transform ζ μ) (π.characters Z η p) (π.characters Z η p)

variable [μ.WeaklyRegular] (ν : Measure (Unit → Circle)) [IsProbabilityMeasure ν]
  [ν.IsMulLeftInvariant] (hZ : IsClosed (Z : Set (normOne F))) (hζ : Continuous ζ)

include ν hZ hζ in
theorem sumOrbital_congr (t : TensorSum (π.Schwartz ζ))
    (h : s.eval (π.transform ζ μ) = t.eval (π.transform ζ μ)) :
    π.sumOrbital s = π.sumOrbital t := by
  have he := TensorSum.eval_congr (π.transform_injective μ ν hZ hζ) h CentralSchwartz.toFunLinear
  funext x
  exact congrFun (congrFun he x) x

variable [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]

/-- The sum of the truncated distributions on a presentation. -/
def sumDistribution : ℂ := ∑ i, π.distribution (s.left i) (s.right i) μ

variable [MeasurableSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]
  [BorelSpace (CompactTorus.Param Z (ζ.comp (π.includeCentral Z)) × (Unit → Circle))]

include hZ hζ in
theorem sumDistribution_spectral :
    Integrable (π.sumSpectral s μ) (LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν) ∧
    π.sumDistribution s μ = ∫ p, π.sumSpectral s μ p
      ∂LatticeTorus.orbitMeasure (CompactTorus.Param Z η) ν := by
  have h i := π.distribution_spectral (s.left i) (s.right i) μ ν hZ hζ
  have he : π.sumSpectral s μ = fun p => ∑ i,
      Function.uncurry (π.spectral (s.left i) (s.right i) μ) p := rfl
  rw [he, integral_finsetSum _ (fun i _ => (h i).1)]
  exact ⟨integrable_finsetSum _ (fun i _ => (h i).1),
    Finset.sum_congr rfl (fun i _ => (h i).2)⟩

end SLTwo.Uniformizer

namespace SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [LocallyCompactSpace F] (π : Uniformizer F) {ζ : π.central ⊥ →* Circle}
  (s : TensorSum (π.Schwartz ζ))
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  [MeasurableSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [BorelSpace (normOne F ⧸ (⊥ : Subgroup (normOne F)))]
  [MeasurableSpace (diagonal F ⧸ π.central ⊥)] [BorelSpace (diagonal F ⧸ π.central ⊥)]
  (μ : Measure (normOne F ⧸ (⊥ : Subgroup (normOne F)))) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [MeasurableSpace (diagonal F ⧸ (⊤ : Subgroup (diagonal F)))]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

theorem sumDistribution_regular (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) :
    Integrable (π.sumOrbital s) dt ∧
    π.sumDistribution s μ = ∫ x in regularDiagonal F, π.sumOrbital s x ∂dt := by
  have h i := π.integrable_pair μ dt (s.left i) (s.right i) ht
  have he : π.sumOrbital s = fun x => ∑ i, s.left i x * conj (s.right i x) := rfl
  rw [he, integral_finsetSum _ (fun i _ => (h i).integrableOn)]
  exact ⟨integrable_finsetSum _ (fun i _ => h i),
    Finset.sum_congr rfl (fun i _ => π.distribution_regular μ dt (s.left i) (s.right i) ht)⟩

end SLTwo.Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace
