import Langlands.Stabilization.StandardModel.DatumStabilizer

/-! # The barred centralizer of the lifted parameter -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient DatumSign DatumStabilizer
universe u v
namespace EmbeddedQuotient

variable {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
  {ψ : ParameterImage L P} (B : Barred ψ.centralizer (fixedG L.untwisted))
  (D : EndoscopicDatum L.untwisted (1 : W → ComplexGL L.untwisted.n))
  (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group)
  (Q : Barred (image B D.dual) (image B (fixedH D)))

/-- Forget the restriction of the parameter's target. -/
def inclusion : (lift D ψ h).centralizer →* ψ.centralizer :=
  Subgroup.inclusion (fun _ hx => ⟨D.dual_le hx.1,hx.2⟩)

/-- Restrict the ambient projection and corestrict to the projected endoscopic centralizer. -/
def project : (lift D ψ h).centralizer →* image B D.dual :=
  ((B.group.subtype.comp B.proj).comp (inclusion D h)).codRestrict _
    (fun x => ⟨inclusion D h x,x.property.1,rfl⟩)

/-- The composite realizes the same matrix quotient directly from the lifted parameter. -/
structure Comparison : Prop where
  onto : Function.Surjective (project B D h)
  quotient : CentralQuotient (Q.proj.comp (project B D h))
  kernel : (Q.proj.comp (project B D h)).ker.map (lift D ψ h).centralizer.subtype = fixedH D
  components : (Subgroup.connectedComponentOfOne (lift D ψ h).centralizer).map
    (Q.proj.comp (project B D h)) = Subgroup.connectedComponentOfOne Q.group
  order : Nat.card Q.proj.ker = barredCentreOrder D

variable {B D h Q}

/-- Reuse the quotient group and the composite projection. -/
def Comparison.barred (c : Comparison B D h Q) : Barred (lift D ψ h).centralizer (fixedH D) :=
  ⟨Q.m,Q.group,Q.proj.comp (project B D h),c.quotient,c.kernel,Q.reductive,c.components⟩

theorem Comparison.component_order (c : Comparison B D h Q) :
    Nat.card (lift D ψ h).Components = componentOrder Q.group :=
  Nat.card_congr ((lift D ψ h).barredEquiv c.barred).toEquiv

end EmbeddedQuotient

/-- The fixed-centre and component factors are those of the lifted parameter. -/
def EmbeddedQuotientStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : MatrixLGroup W} {P : Type v} [Group P]
    (ψ : ParameterImage L P) (B : Barred ψ.centralizer (fixedG L.untwisted))
    (D : StandardEndoscopicDatum L) (h : ∀ x, (ψ.matrix x, ψ.projection x.1) ∈ D.group)
    (Q : Barred (image B D.dual) (image B (fixedH D))),
    Algebraic L.dual → EmbeddedQuotient.Comparison B D h Q

end Langlands.Stabilization.StandardModel
