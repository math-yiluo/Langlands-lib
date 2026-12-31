import Langlands.Stabilization.TwistedElliptic.ConnectedExpansion
import Langlands.Stabilization.TwistedElliptic.RationalExpansionProof

/-! # Coefficient and Haar conversion on a fixed family of stable values -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer Endoscopy Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient CoefficientConversion OrbitalAverage

universe u v

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{0}}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {Idx : Type*}

/-- Coefficient data for an indexed family. Several indices may use the same
endoscopy. The arithmetic comparison at each index is independent of the values
to which the coefficients are applied. -/
structure WeightedFamily (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (ha : EndoscopicAutomorphismStatement.{0}) (B : TwistedMatrixLGroup W) (Idx : Type*) where
  endoscopy : Idx → EllipticEndoscopy L
  meas : ∀ i, (endoscopy i).Measures D ha
  cocycle : Idx → W → ComplexGL B.n
  datum : ∀ i, EndoscopicDatum B (cocycle i)
  model : ∀ i, GlobalData F (datum i)
  reductive : B.toMatrixLGroup.IsReductiveModel
  witness : ∀ i, ComparisonWitness hG (meas i) (model i)

namespace WeightedFamily

variable (Y : WeightedFamily hG D ha B Idx) (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)

/-- The raw coefficients are computed with the given measures and matrix data. -/
theorem coefficients (i : Idx) :
    jacobian θ = (j (Y.model i) : ℝ) ∧ 0 < jacobian θ ∧
    (Y.meas i).coefficient M N = (ksCoefficient (Y.model i) : ℝ) ∧
    (ksCoefficient (Y.model i) : ℝ) = jacobian θ * (mwCoefficient (Y.model i) : ℝ) ∧
    (Y.meas i).coefficient M N / jacobian θ = (mwCoefficient (Y.model i) : ℝ) ∧
    ((Y.meas i).coefficient M N = (mwCoefficient (Y.model i) : ℝ) ↔ jacobian θ = 1) :=
  (Y.witness i).formulas M N Y.reductive connectedTamagawa splitMeasureStatement ellipticIndex

variable (s : Idx → ℂ)

def labesse (i : Idx) : ℂ := ((Y.meas i).coefficient M N : ℂ) * s i
def ks (i : Idx) : ℂ := (ksCoefficient (Y.model i) : ℂ) * s i
def mw (i : Idx) : ℂ := (mwCoefficient (Y.model i) : ℂ) * s i

theorem labesse_eq_ks : Y.labesse M N s = Y.ks s := by
  funext i
  rw [labesse, ks, (Y.coefficients M N i).2.2.1, Complex.ofReal_ratCast]

theorem labesse_eq_mul_mw :
    Y.labesse M N s = fun i => (jacobian θ : ℂ) * Y.mw s i := by
  funext i
  rw [labesse, mw, (Y.coefficients M N i).2.2.1, (Y.coefficients M N i).2.2.2.1,
    Complex.ofReal_mul, Complex.ofReal_ratCast, mul_assoc]

/-- Conversion in both directions, including convergence of the outer series. -/
theorem hasSum_iff (hr : SplitRegular θ) (t : ℂ) :
    HasSum (Y.labesse M N s) ((jacobian θ : ℂ) * t) ↔ HasSum (Y.mw s) t := by
  rw [Y.labesse_eq_mul_mw]
  constructor
  · intro h
    have hn := Complex.ofReal_ne_zero.mpr (jacobian_pos θ hr).ne'
    simpa only [inv_mul_cancel_left₀ hn] using h.mul_left (jacobian θ : ℂ)⁻¹
  · exact fun h => h.mul_left _

theorem summable_iff (hr : SplitRegular θ) :
    Summable (Y.labesse M N s) ↔ Summable (Y.ks s) ∧ Summable (Y.mw s) := by
  refine ⟨fun h => ⟨Y.labesse_eq_ks M N s ▸ h, ?_⟩, fun h => by rw [Y.labesse_eq_ks]; exact h.1⟩
  rw [Y.labesse_eq_mul_mw] at h
  exact (summable_mul_left_iff (Complex.ofReal_ne_zero.mpr (jacobian_pos θ hr).ne')).mp h

variable {ω : Character G} {Γ : Set (EllipticPoint hG θ)} {f : Test G}

/-- The rational series converges independently. The two normalized equalities
on a fixed family are equivalent to the raw one on that family. -/
theorem trace_iff (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hw : TrivialOnRational ω) (hf : IsTest hG f) :
    (Summable fun p : Γ => M.term ω f p.val) ∧
    (HasSum (Y.labesse M N s) (M.ellipticTrace Γ ω f) ↔
      HasSum (Y.ks s) (M.ellipticTrace Γ ω f) ∧
      HasSum (Y.mw s) (∑' p : Γ, M.term ω f p.val)) := by
  refine ⟨((rationalExpansion hG θ hθ hr).2.2 M Γ hΓ ω f hw hf).2.2.1, ?_⟩
  constructor
  · exact fun h => ⟨by rw [← Y.labesse_eq_ks M N]; exact h, (Y.hasSum_iff M N s hr _).mp h⟩
  · exact fun h => (Y.hasSum_iff M N s hr _).mpr h.2

/-- The ratio for arbitrary linear coordinates on the moving split space. -/
theorem moving_haar_iff (hr : SplitRegular θ)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : MovingHaar.Space θ ≃ₗ[ℝ] E)
    (ν : Measure E) [ν.IsAddHaarMeasure] (t : ℂ) :
    HasSum (Y.labesse M N s) t ↔ HasSum (Y.mw s) ((MovingHaar.ratio e ν hr : ℂ) * t) := by
  rw [MovingHaar.ratio_eq, Complex.ofReal_inv, ← Y.hasSum_iff M N s hr,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jacobian_pos θ hr).ne')]

end WeightedFamily

namespace MatrixPairing

variable {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {A₀ : EllipticEndoscopy L} {P₀ : MatrixPairing A₀.E.torus A₀.M.group U}
  {p : EllipticPoint hG θ} {R : Kappa.Resolution p}
  {A : Idx → EllipticEndoscopy L} {a : Idx → W → ComplexGL B.n}
  {d : ∀ i, EndoscopicDatum B (a i)}

/-- One auxiliary torus and arithmetic tests on each marking give the comparison
for all stable values on this index set. -/
def NormMark.weightedFamily [IsTopologicalGroup W] [BaireSpace W]
    (h₀ : P₀.NormMark) (r : A₀.E.torus.InnerTorusAlignment D R)
    (hB : B.toMatrixLGroup.IsReductiveModel) (M : EllipticMeasures hG θ)
    (P : ∀ i, MatrixPairing (A i).E.torus (A i).M.group (d i))
    (agree : ∀ i, P₀.CompatibleEmbedding (P i)) (meas : ∀ i, (A i).Measures D ha)
    (marks : ∀ i, (P i).AmbientMarking)
    (functorial : ∀ i, (A i).I.Functorial (A i).I)
    (tests : ∀ i, ∃ level : (P i).ArithmeticLevel, (P i).ArithmeticTests (P i) level) :
    WeightedFamily hG D ha B Idx where
  endoscopy := A
  meas := meas
  cocycle := a
  datum := d
  model i := (P i).globalData
  reductive := hB
  witness i := by
    apply h₀.connectedWitness r hB M (marks i).normMark (agree i) (meas i)
    obtain ⟨level, hl⟩ := tests i
    exact (P i).transports ((P i).characterComparison_of_tests (P i) level
      (marks i) (marks i) rfl rfl (functorial i) preCharacter hl)

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
