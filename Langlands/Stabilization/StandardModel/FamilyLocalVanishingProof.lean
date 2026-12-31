import Langlands.Stabilization.StandardModel.FamilyLocalVanishing

/-! # Detecting factors for the two actual spectra -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered FamilyTraces
universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g

section
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {I : Type i}
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (H : HeckeSystem Z I) (datum : I → EndoscopicDatum L a)
  (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G)
  {D : ComponentTerms.{0,0}} {B : SpectralSide.{0,0,i,i} D}
  {P : PlaceExpansion.{0,0,0,0,t,l,k} D} {q : Place F} {e : I}
  (Y : FamilySystem.AtPlace.{w,i,0,0,0,0,0,t,l,k,y} (H.family datum ell σ) e q P)
  (T : FamilySystem.Expansion.{w,i,0,0,0,i,i,i,0} (H.family datum ell σ) B)

private theorem factorsOfComparison (nonzero : HeckeNonzeroStatement.{0})
    (occ : HeckeFactorOccurrenceStatement.{w,i,i,0,d,a₁,b₁,c₁,y₁})
    (detect : HeckeFactorDetectionStatement.{w,i,i,0,d,a₁,b₁,c₁,y₁})
    (hc : ∀ b, (H.Y b).D.X = ⊥) (sep : ∀ b, (H.Y b).D.SeparatesIdentity (σ b))
    (hu : ∀ l, (T.rep l).PreservesInner)
    (hp : ComparisonPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} H datum ell σ T.volume Y) :
    FactorPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} H datum ell σ Y T := by
  intro j V
  obtain ⟨K,hV,hj,heq,ha,hl,C,central,hC,hex,hr,hq⟩ := hp j V
  let K' : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y₁,i,0} T.positive := {
    τ := K.τ
    S := K.S
    U := K.U
    B := K.B
    system := K.system
    loc := K.loc
    source := K.source
    target := K.target
    restrictRow := K.restrictRow
    P := K.P
    R := K.R
    active := ∅
    unramified := fun l => False.elim l.property
    label := fun l => False.elim l.property
    coordinate := fun l => False.elim l.property }
  let C' : ∀ b, K'.CompactCoordinates b := fun b =>
    ⟨(C b).ordinary, (C b).point, (C b).scale, (C b).pull, (C b).arch, (C b).level,
      (C b).finite, (C b).outside⟩
  have coord : K'.CoordinateData C' := ⟨hC.finiteType, hC.forward, hC.backward, hC.calibrated⟩
  refine ⟨K',hV,hj,heq,ha,hl,C',central,coord,?_,?_,hq⟩
  · refine detect.2 occ K' C' coord (fun l => hu l.val) ?_ hex
    intro l
    exact nonzero (K'.B.target (K'.fixedDatum l)) (T.rep l.val) (hc _) (sep _)
      (T.irreducible l.val).1
  · exact ⟨hr.blocks,hr.twist,hr.transfer,hr.stable,hr.separate,hr.standards,hr.charts⟩
end

/-- The same local spectra suffice for the ordinary and enlarged identities. -/
theorem familyLocalVanishing :
    FamilyLocalVanishingStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g} := by
  intro nonzero occ detect vanish aux hs ha F _ _ K _ _ _ A N Z E W _ _ L a B P C' J e t₀ c₀ U₀
    cov res V _ M R _ ψ p q X Q hadm hsym lifts hspec hc coverage sep Y hp U series
  obtain ⟨he,⟨π⟩,h⟩ := vanish aux hs ha J e t₀ c₀ U₀ cov res X Q hadm hsym lifts hspec hc
    coverage U series
  let T := expansion J t₀ c₀ U₀ hs ha e.val he X cov π
  have hu : ∀ l, (T.rep l).PreservesInner := fun l =>
    (aux.factors.factors.copy (J.stage l.1).D (B.M l.1.val).T.transfer.val t₀ c₀ (coverage l.1)
      l.2 (π l).val (π l).property).1
  constructor
  · exact ((h π).1 (factorsOfComparison B J.datum J.ell J.σ Y T nonzero occ detect hc sep hu hp)).2
  intro b Uᵥ Wᵥ _ Lᵥ Rᵥ _ ψᵥ pᵥ Xᵥ xᵥ D hG hi hb hf hl ht
  obtain ⟨πᵥ,onSummands,hv⟩ := (h π).2 b Uᵥ Xᵥ xᵥ D hG hi hb hf hl ht
  let Tᵥ := FamilyCompanion.expansion T b Uᵥ hs Xᵥ xᵥ D πᵥ
  have huᵥ : ∀ l, (Tᵥ.rep l).PreservesInner := by
    rintro (l | l)
    · exact hu l
    · exact (onSummands l).1
  exact (hv (factorsOfComparison B J.datum J.ell J.σ Y Tᵥ nonzero occ detect hc sep huᵥ hp)).2

end Langlands.Stabilization.StandardModel
