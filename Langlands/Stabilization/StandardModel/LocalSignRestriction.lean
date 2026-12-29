import Langlands.Stabilization.StandardModel.FixedSign

/-! # Local values on the parameter factors of the fixed Lie algebra -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic ParameterImage TensorTypes
universe u v w f r
namespace LocalSign

variable {F : Type f} [Field F] [NumberField F] {P : Type v} [Group P]

/-- Matrix representations up to change of basis, with dimension allowed to vary. -/
abbrev Classes (H : Type r) [Group H] :=
  Quot (fun a b : Σ m, H →* ComplexGL m => Equivalent a.2 b.2)

/-- One local source at each place, with a scalar on its representation classes. -/
structure Values (F : Type f) [Field F] [NumberField F] where
  source : Global.Place F → Type r
  [group : ∀ w, Group (source w)]
  value : ∀ w, Classes (source w) → ℂ

attribute [instance] Values.group

abbrev Maps (U : Values.{f,r} F) (P : Type v) [Group P] := ∀ w, U.source w →* P

def Conjugate {U : Values.{f,r} F} (a b : Maps U P) : Prop :=
  ∀ w, ∃ p : P, ∀ g, p * a w g = b w g * p

def evaluate (U : Values.{f,r} F) (a : Maps U P) (w : Global.Place F)
    {m : ℕ} (ρ : P →* ComplexGL m) : ℂ :=
  U.value w (Quot.mk _ ⟨m,ρ.comp (a w)⟩)

variable {W : Type u} [Group W] {L : MatrixLGroup W} {ψ : ParameterImage L P}
  {A : ψ.AdjointBasis}

/-- The prescription on the actual constituents of a given basis. -/
def Uses (U : Values.{f,r} F) (a : Maps U P) (R : RootNumbers A F) : Prop :=
  ∀ k w, R.localValue w (A.factor k).mu = evaluate U a w (A.factor k).mu

end LocalSign
open LocalSign

def LocalSignRestrictionStatement : Prop := TensorTypesStatement.{v} →
  EigenCopiesStatement.{u,v} → EigenCopiesStatement.{w,v} →
  ∀ {P : Type v} [Group P] {W : Type u} [Group W] {L : MatrixLGroup W}
    {ψ : ParameterImage L P} {A : ψ.AdjointBasis}
    {W' : Type w} [Group W'] {L' : MatrixLGroup W'} {ψ' : ParameterImage L' P}
    {A' : ψ'.AdjointBasis} {s : ψ.centralizer}, FixedSign.Embedding A A' s →
    (∀ k, ∃ j, Equivalent (A'.factor k).mu (A.factor j).mu ∧
      Equivalent (A'.factor k).nu (A.factor j).nu) ∧
    ∀ {F : Type f} [Field F] [NumberField F] (U : Values.{f,r} F) (a b : Maps U P),
      Conjugate b a → ∀ R : RootNumbers A F, Uses U a R →
      (∃ R' : RootNumbers A' F, Uses U b R') ∧
      ∀ R' : RootNumbers A' F, Uses U b R' → FixedSign.Compatible R R'

end Langlands.Stabilization.StandardModel
