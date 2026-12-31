import Langlands.Stabilization.StandardModel.EmbeddedClasses

/-! # The principal class in the embedded family -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient DatumSign EmbeddedClasses
universe u v
namespace EmbeddedPrincipal

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {ψ : ParameterImage L P} {B : Barred ψ.centralizer (fixedG L.untwisted)}
  (A : EmbeddedClasses.Family B)

/-- The embedded subgroup is the full ambient L-group. -/
def Principal (y : A.Y) : Prop := (A.entry y).D.group = L.untwisted.group

/-- The orders and connected constant on the principal term. -/
structure Values (y : A.Y) : Prop where
  label : ψ.proj (A.t y) = ψ.s
  centre : Nat.card (A.orbitDatum y).Q.proj.ker = 1
  outer : Nat.card (A.orbitDatum y).Out = 1
  components : componentOrder (A.orbitDatum y).Q.group = Nat.card ψ.Components
  constant : ∀ σ : Sigma, SigmaQuotient σ →
    σ (neutral (A.orbitDatum y).Q.group) = σ (neutral B.group)

end EmbeddedPrincipal
open EmbeddedPrincipal

/-- Principal membership, uniqueness, existence and evaluation for the embedded family. -/
def EmbeddedPrincipalStatement : Prop :=
  ParameterImageStatement.{u,v,0} → OrbitComponentsStatement →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {B : Barred ψ.centralizer (fixedG L.untwisted)}
    (A : EmbeddedClasses.Family B),
    (∀ y, Principal A y ↔ B.proj (A.t y) = B.proj ψ.distinguished) ∧
    (∀ y z, Principal A y → Principal A z → y = z) ∧
    ((∃ y, Principal A y) ↔ Finite (Subgroup.center (neutral B.group))) ∧
    ∀ y, Principal A y → Values A y

end Langlands.Stabilization.StandardModel
