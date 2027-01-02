import Langlands.TraceFormula.TwistedDiscrete.IntertwiningGerms

/-! The projected ordered expansion of a finite block of the intertwining family. -/

noncomputable section
set_option autoImplicit false

open Module Filter Classical
open scoped Topology

namespace Langlands.TraceFormula.TwistedDiscrete

open TwistedCoroots ProjectedWalls CompatibleFan IntertwiningGerms OrderedIntertwiners

namespace OperatorExpansion

variable {H A ι Par C I : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup A] [Module ℝ A]
    {E : Par → Type*} [∀ Q, NormedAddCommGroup (E Q)] [∀ Q, NormedSpace ℂ (E Q)]
    (S : Submodule ℝ A) (t : Module.End ℝ A) (π : H →ₗ[ℝ] A) (v : ι → H)
    (b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t)) (P : Par)
    (M : ∀ Q R, (H →ₗ[ℝ] ℂ) → E R →L[ℂ] E Q) (Φ : ι → ∀ Q R, ℂ → E R →L[ℂ] E Q)

/-- The imaginary parameter on ordinary heights obtained from a real quotient parameter. -/
def axis (ℓ : Dual ℝ (A ⧸ relations S t)) : H →ₗ[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.toLinearMap.comp (ℓ.comp (project S t π))

/-- The complete term of the operator expansion, including the projected volume. -/
def term (X : Choices S t π v Par) (β : Tuples S t π v) (z : H →ₗ[ℝ] ℂ) : E P →L[ℂ] E P :=
  (covolume S t π v b β / (Nat.factorial (degree S t) : ℝ)) •
    linked (atPoint M z) P (X β) (fun i => delta v Φ z (β.val i) (X β i).1 (X β i).2)
      P (List.ofFn id)

/-- Sum in which the terms are written with consecutive connectors. -/
def orderedSum [Fintype ι] (X : Choices S t π v Par) (z : H →ₗ[ℝ] ℂ) : E P →L[ℂ] E P :=
  ∑ β, term S t π v b P M Φ X β z

/-- The individual imaginary-axis term in the coordinates of its own projected basis. -/
def axisTerm (X : Choices S t π v Par) (β : Tuples S t π v)
    (ℓ : Dual ℝ (A ⧸ relations S t)) : E P →L[ℂ] E P :=
  (covolume S t π v b β / (Nat.factorial (degree S t) : ℝ)) •
    axisWord (atPoint M (axis S t π ℓ)) P (X β)
      (fun i => Φ (β.val i) (X β i).1 (X β i).2) (coordinates β.property ℓ)

/-- The statement for one choice of chamber data and one family of operators. -/
def Formula [Fintype ι] [Fintype C] [Fintype I] (d : Basis I ℝ H)
    (pos : Par → ι → Prop) (r : C → Par)
    (w : C → Basis (Fin (degree S t)) ℝ (A ⧸ relations S t)) : Prop :=
  (regular S t b w).NeBot ∧ (∃ μ, GeneralPosition S t π v μ) ∧
  ∀ μ, GeneralPosition S t π v μ → (∃! X, Selects S t π v pos μ X) ∧
    ∀ X, Selects S t π v pos μ X →
      (∀ z, RegularAt v M Φ z d pos →
        Tendsto (chamberSum S t π b w r (family M z P)) (regular S t b w)
          (𝓝 (orderedSum S t π v b P M Φ X z)) ∧
        AnalyticAt ℂ (fun x : I → ℂ => orderedSum S t π v b P M Φ X (z + d.constr ℝ x)) 0 ∧
        (degree S t = 0 → orderedSum S t π v b P M Φ X z = 1)) ∧
      ∀ ℓ, RegularAt v M Φ (axis S t π ℓ) d pos →
        (∀ β, term S t π v b P M Φ X β (axis S t π ℓ) = axisTerm S t π v b P M Φ X β ℓ) ∧
        Tendsto (chamberSum S t π b w r (family M (axis S t π ℓ) P)) (regular S t b w)
          (𝓝 (∑ β, axisTerm S t π v b P M Φ X β ℓ))

end OperatorExpansion

/-- The twisted finite-block formula at regular points, with the identity twist included. -/
def TwistedOperatorFormulaStatement : Prop :=
  ∀ {H A ι Par C I : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [Fintype C]
    [Fintype I] {E : Par → Type*} [∀ Q, NormedAddCommGroup (E Q)]
    [∀ Q, NormedSpace ℂ (E Q)] [∀ Q, FiniteDimensional ℂ (E Q)]
    (S : Submodule ℝ A) (π : H →ₗ[ℝ] A) (v : ι → H) (d : Basis I ℝ H)
    (pos : Par → ι → Prop) (P : Par) (r : C → Par)
    (M : ∀ Q R, (H →ₗ[ℝ] ℂ) → E R →L[ℂ] E Q) (Φ : ι → ∀ Q R, ℂ → E R →L[ℂ] E Q),
    Chambers v pos P →
    (∀ (t : Module.End ℝ A) (b : Basis (Fin (degree S t)) ℝ (A ⧸ relations S t))
       (w : C → Basis (Fin (degree S t)) ℝ (A ⧸ relations S t)),
       Induced S t π v pos r w → OperatorExpansion.Formula S t π v b P M Φ d pos r w) ∧
    (relations S 1 = S ∧ degree S 1 = finrank ℝ (A ⧸ S) ∧
      ∀ (b : Basis (Fin (degree S 1)) ℝ (A ⧸ relations S 1))
        (w : C → Basis (Fin (degree S 1)) ℝ (A ⧸ relations S 1)),
        Induced S 1 π v pos r w → OperatorExpansion.Formula S 1 π v b P M Φ d pos r w)

end Langlands.TraceFormula.TwistedDiscrete
