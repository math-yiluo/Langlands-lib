import Langlands.Stabilization.TwistedElliptic.TamagawaTraceTests
import Langlands.Analysis.OperatorTrace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Powers of a spherical operator in the simple trace comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints TraceDensity Analysis.OperatorIdeals

universe u

namespace TraceDensity

/-- Moments of a bounded multiplier with an absolutely continuous parameter law.
In one circle coordinate the multiplier is Laurent polynomial with positive top degree. -/
def HasLaurentMoments (m : ℕ → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (N : Measure Y) (_ : IsFiniteMeasure N)
    (σ : Measure Circle) (_ : IsFiniteMeasure σ) (_ : NullSingletonClass σ)
    (P : Measure (Y × Circle)) (_ : IsProbabilityMeasure P) (h : Y × Circle → unitInterval),
    P ≪ N.prod σ ∧ Measurable h ∧
    (∀ y, ∃ (p : Polynomial ℂ) (d : ℕ), d < p.natDegree ∧
      ∀ z : Circle, p.eval (z : ℂ) = (h (y, z) : ℝ) * (z : ℂ) ^ d) ∧
    ∀ k, m k = ∫ t, (h t : ℝ) ^ k ∂P

variable {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
  {d : ℕ}

/-- A trace-class base test and commuting positive contraction on a rational domain.
The common scalars `r` account for the terms other than the identity in the geometric trace. -/
def GaugeLevel.HasPowerTrace (a : GaugeLevel A d) (D : Set (AdelicGroupPoints F A))
    (m r : ℕ → ℝ) : Prop :=
  let dm := (a.m.map Subtype.val).restrict D
  ∃ (T H : Lp ℂ 2 dm →L[ℂ] Lp ℂ 2 dm) (g : ℕ → C_c(AdelicGroupPoints F A, ℂ)),
    IsTraceClass T ∧ Commute T H ∧ H.IsSymmetric ∧ ‖H‖ ≤ 1 ∧
    (∀ x, 0 ≤ (inner ℂ x (H x)).re) ∧ ∀ k,
    (g k 1).re = m k ∧ (operatorTrace (T * H ^ k)).re = a.t * m k + r k ∧
    ∀ φ : Lp ℂ 2 dm, ((T * H ^ k) φ : AdelicGroupPoints F A → ℂ) =ᵐ[dm] fun x =>
      ∫ y, (∑' q : rationalSubgroup F A, g k (x⁻¹ * q.val * y)) * φ y ∂dm

end TraceDensity

/-- Comparison of operator traces under variation by spherical powers. -/
def KottwitzHeckePowersStatement : Prop :=
  NumberFieldHassePrincipleStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel A d), IsSimplyConnected A → ¬ IsQuasiSplit A →
    a.ProductNormalized →
    (∀ {B : GroupScheme (Spec (CommRingCat.of F))} {j : ℕ} (b : GaugeLevel B j),
      j < d → IsSimplyConnected B → b.ProductNormalized → b.t = 1) →
    ∀ (Q : QuasiSplitInnerForm A) {e : ℕ} (a₀ : GaugeLevel Q.model e),
    a₀.ProductNormalized →
    ∀ (D : Set (AdelicGroupPoints F A)) (D₀ : Set (AdelicGroupPoints F Q.model)),
    IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val) →
    IsFundamentalDomain (rationalSubgroup F Q.model) D₀ (a₀.m.map Subtype.val) →
    ∃ (m r : ℕ → ℝ), HasLaurentMoments m ∧ a.HasPowerTrace D m r ∧ a₀.HasPowerTrace D₀ m r

/-- Spherical power traces suffice for the paired real tests. -/
def KottwitzHeckePowersReductionStatement : Prop :=
  KottwitzHeckePowersStatement.{u} → KottwitzGaugeTraceTestsStatement.{u}

end Langlands.Stabilization.TwistedElliptic
