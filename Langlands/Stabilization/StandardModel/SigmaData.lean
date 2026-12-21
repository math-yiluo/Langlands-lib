import Langlands.Stabilization.Coefficient.Geometry

/-! # The elliptic expansion in a complex reductive group -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

variable {n : ℕ} (G : Subgroup (ComplexGL n))

/-- Zariski closed in the general linear group. -/
def Algebraic : Prop :=
  ∀ x : ComplexGL n, (∀ p : MvPolynomial (Fin n × Fin n) ℂ,
    (∀ y ∈ G, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0) →
      MvPolynomial.eval (fun ij => x.val ij.1 ij.2) p = 0) → x ∈ G

/-- Trivial unipotent radical, allowing disconnected reductive groups. -/
def Reductive : Prop :=
  Algebraic G ∧ ∀ U : Subgroup (ComplexGL n), U ≤ G → Algebraic U → neutral U = U →
    (∀ g ∈ G, ∀ u ∈ U, g * u * g⁻¹ ∈ U) →
    (∀ u ∈ U, IsNilpotent (u.val - 1)) → U = ⊥

/-- The component of `g` for `g ∈ G`. -/
def Component (g : ComplexGL n) : Set (ComplexGL n) := {x | x * g⁻¹ ∈ neutral G}

/-- Centralizer of a representative in the identity component. -/
def cent (s : ComplexGL n) : Subgroup (ComplexGL n) :=
  neutral G ⊓ Subgroup.centralizer {s}

/-- Ellipticity uses the centre of the *connected* centralizer. -/
def Elliptic (s : ComplexGL n) : Prop :=
  Module.End.IsSemisimple (Matrix.toLin' s.val) ∧ Finite (Subgroup.center (neutral (cent G s)))

/-- A finite transversal for the elliptic classes in `S`, under the identity component. -/
def EllReps (S : Set (ComplexGL n)) (R : Finset (ComplexGL n)) : Prop :=
  (∀ r ∈ R, r ∈ S ∧ Elliptic G r) ∧
  ∀ s ∈ S, Elliptic G s → ∃! r, r ∈ R ∧ ∃ g ∈ neutral G, g * s * g⁻¹ = r

/-- Real-valued constants in all faithful matrix realizations. -/
abbrev Sigma := ∀ {n : ℕ}, Subgroup (ComplexGL n) → ℝ

/-- The elliptic side. `R` enumerates the classes via `EllReps`. -/
def eWeight (σ : Sigma) (H : Subgroup (ComplexGL n)) (R : Finset (ComplexGL n)) : ℝ :=
  ∑ s ∈ R, (componentOrder (cent H s) : ℝ)⁻¹ * σ (neutral (cent H s))

/-- Extend by zero off the domain and impose vanishing for infinite centre. -/
def SigmaSupport (σ : Sigma) : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), σ H ≠ 0 →
    Reductive H ∧ neutral H = H ∧ Finite (Subgroup.center H)

/-- Injectivity of the elliptic expansion on supported families. For each group
it suffices to compare on one common transversal. -/
def SigmaUniquenessStatement : Prop :=
  ∀ σ τ : Sigma, SigmaSupport σ → SigmaSupport τ →
    (∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Reductive H → neutral H = H →
      Finite (Subgroup.center H) → ∃ R, EllReps H H R ∧ eWeight σ H R = eWeight τ H R) →
    @σ = @τ

end Langlands.Stabilization.StandardModel
