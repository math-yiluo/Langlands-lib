import Langlands.Stabilization.Coefficient.Geometry

/-! # Transport of ordinary endoscopic indices between dual models -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient
universe u v
namespace DatumTransport

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {a : W → ComplexGL L.untwisted.n} (D : EndoscopicDatum L.untwisted a)

/-- Two ambient dual elements are conjugate by the endoscopic extension. -/
def Related (x y : L.untwisted.dual) : Prop := ∃ g ∈ D.group, g.1 * x.val = y.val * g.1

/-- The action of the endoscopic element on the ambient dual group. -/
def Acts (x y : L.untwisted.dual) : Prop := D.s * x.val = y.val * D.s

variable {V : Type v} [Group V] [TopologicalSpace V] {M : MatrixLGroup V}
    {b : V → ComplexGL M.untwisted.n} (E : EndoscopicDatum M.untwisted b)

/-- The dual group isomorphism preserves the endoscopic dual subgroup,
conjugacy by the extension, and the action of the endoscopic element. -/
structure Compatible (e : L.untwisted.dual ≃* M.untwisted.dual) : Prop where
  dual : ∀ x : L.untwisted.dual, x.val ∈ D.dual ↔ (e x).val ∈ E.dual
  related : ∀ x y, Related D x y ↔ Related E (e x) (e y)
  acts : ∀ x y, Acts D x y ↔ Acts E (e x) (e y)

end DatumTransport

/-- The barred centre and the outer automorphism group have invariant orders
under a compatible change of dual model. -/
def DatumTransportStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    {a : W → ComplexGL L.untwisted.n} (D : EndoscopicDatum L.untwisted a)
    {V : Type v} [Group V] [TopologicalSpace V] {M : MatrixLGroup V}
    {b : V → ComplexGL M.untwisted.n} (E : EndoscopicDatum M.untwisted b)
    (e : L.untwisted.dual ≃* M.untwisted.dual), DatumTransport.Compatible D E e →
    (∀ x : L.untwisted.dual, (x.val ∈ fixedG L.untwisted ↔ (e x).val ∈ fixedG M.untwisted) ∧
      (x.val ∈ fixedH D ↔ (e x).val ∈ fixedH E) ∧
      (x.val ∈ D.aut ↔ (e x).val ∈ E.aut) ∧
      (x.val ∈ D.outKernel ↔ (e x).val ∈ E.outKernel)) ∧
    barredCentreOrder D = barredCentreOrder E ∧ Nat.card D.Out = Nat.card E.Out

end Langlands.Stabilization.StandardModel
