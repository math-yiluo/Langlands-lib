import Langlands.Stabilization.StandardModel.CriticalPlace
import Mathlib.Tactic.Linarith

/-! # The four properties of the expansion at the selected place -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open Coefficient Global Global.HeckeData ParameterImage

universe u v i t r k y

namespace CriticalPlace

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F} {q : Place F}
    {X : ComponentForms ψ D σ p} (V : CriticalPlace.{u,v,t,r,k,y} X q)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    (ε : V.packet.Pi → V.packet.R →* ℂˣ)

private theorem factors (h : TwoPlaceProductStatement) (hV : V.Realizes) :
    (V.expansion hs ha ε).Factorizes := by
  intro x f g
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hV x
  let eval := fun l m => ((hs D σ p X.split).2 l m).exists.choose (D.prodAt σ q V.split f g)
  constructor
  · exact (congrArg₂ eval h₁ h₂).trans (h hs D σ p q V.distinct X.split V.split (V.op x) f g)
  · exact (congrArg₂ eval h₃ h₄).trans (h hs D σ p q V.distinct X.split V.split (V.endo x) f g)

private theorem regular (hc : CriticalComponentsStatement.{u,v,i})
    (hd : ComponentSignsStatement.{u,v,i}) (ht : TorusEllipticStatement.{i})
    (hX : X.Identities hs ha) {I : Type i} [Fintype I] {B : Signs I}
    (d : Determinants B ψ) (hf : Finite ψ.scalars) (hr : Rotations d)
    (hv : V.KernelCondition d) : (V.expansion hs ha ε).Regular (X.terms hs ha).ell := by
  obtain ⟨ρ, hρ, _, hrot⟩ := hc hd ht ψ d
  have he := (hrot X.barred hf hr).1
  intro x hx hxv
  have hx' := (hX.2.1 x).mp hx
  have surj : Function.Surjective ψ.proj := QuotientGroup.mk_surjective
  obtain ⟨g, rfl⟩ := surj x
  apply hv g hxv
  rw [← hρ.2.2 g] at hx'
  have hbits := (he _).mp hx'
  intro z hz
  funext j
  specialize hz j
  rw [ite_eq_left (hbits j.val j.property)] at hz
  change z j = 0
  linarith only [hz]

end CriticalPlace

theorem criticalPlace : CriticalPlaceStatement.{u,v,i,t,r,k,y} := by
  intro htwo hp hlin hc hd ht hs ha W _ L P _ ψ F _ _ G _ D σ p q X V I _ B d
    hX hV hspec hlab hf hr hv
  obtain ⟨htriv, hex⟩ := hp hlin V.packet
  obtain ⟨ε, hε⟩ := hex hspec hlab
  refine ⟨ε, hε, V.factors hs ha ε htwo hV, ?_, ?_, V.regular hs ha ε hc hd ht hX d hf hr hv⟩
  · intro x f
    have hl := (hV x).2.2.2.2 f
    have he := hε.2 (V.loc x) f
    exact ⟨hl.1.trans he.1, hl.2.trans he.2⟩
  · exact fun π r => (htriv π r).mp

end Langlands.Stabilization.StandardModel
