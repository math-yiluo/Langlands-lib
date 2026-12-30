import Langlands.Stabilization.StandardModel.FamilyCofinal

/-! # Cofinal comparison on the two trace expansions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁

namespace FamilyTraces

section
variable {F : Type} [Field F] [NumberField F] {Z : HeckeStage F} {I : Type i}
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} (H : HeckeSystem Z I) (datum : I → EndoscopicDatum L a)
  (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G)
  {D : ComponentTerms.{0,0}} {B : SpectralSide.{0,0,i,i} D}
  {P : PlaceExpansion.{0,0,0,0,t,l,k} D} {q : Place F} {e : I}
  (Y : FamilySystem.AtPlace.{w,i,0,0,0,0,0,t,l,k,y} (H.family datum ell σ) e q P)
  (T : FamilySystem.Expansion.{w,i,0,0,0,i,i,i,0} (H.family datum ell σ) B)

private theorem cofinalOfFactors (M : FamilyCofinalLemmas.{u,i,w,v,r,d,a₁,b₁,c₁,y₁,t₁})
    (V₀ : Finset (FinitePlace F))
    (h : ∀ K : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y₁,i,0} T.positive,
      V₀ ⊆ finitePlacesIn K.S →
      (∀ b : K.U, (H.Y b.val).V ⊆ finitePlacesIn K.S ∧
        ∀ p ∉ finitePlacesIn K.S, (K.B.target b).K p = (H.Y b.val).U.K p) →
      K.active = K.fixedLabels → K.SphericalSupport)
    (hp : FactorPlaces.{i,w,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} H datum ell σ Y T) :
    H.CofinalRows.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁} datum ell σ Y T := by
  intro j V
  obtain ⟨K,hV,hj,heq,ha,hl,C,central,hC,hs,hr,hq⟩ := hp j
    (insert q (V ∪ (Z.V ∪ V₀).image (Sum.inr : FinitePlace F → Place F)))
  have hb : Z.V ∪ V₀ ⊆ finitePlacesIn K.S := by
    intro p hmem
    exact Finset.mem_preimage.mpr (hV (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem))))
  have hq' : q ∈ K.S := hV (Finset.mem_insert_self _ _)
  have hsph := h (K.selected C hs) (Finset.subset_union_right.trans hb) hl rfl
  have hmodel := M.select M.factors K C hs central hC hr hsph
  refine ⟨K.selected C hs, ⟨heq,Finset.subset_union_left.trans hb,ha,central,hq',hmodel,hq hq'⟩,
    ?_, hj, fun p hn => ((hl ⟨j,hj⟩).2 p hn).le⟩
  exact fun _ hv => hV (Finset.mem_insert_of_mem (Finset.mem_union_left _ hv))

end

section
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
  {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (t₀ : ℝ) (c₀ : Z.U.CA Z.D)
  (π : J.Models t₀ c₀)

set_option maxHeartbeats 4000000 in
private theorem ordinarySupport (M : FamilyCofinalLemmas.{u,i,w,v,r,d,a₁,b₁,c₁,y₁,t₁})
    (hc : ∀ b, (B.Y b).D.X = ⊥)
    (hcov : ∀ b : J.simple, (J.stage b).D.Covers (B.M b.val).T.transfer.val t₀ c₀)
    (T : FamilySystem.PositiveExpansion.Localization.{w,i,0,d,a₁,b₁,c₁,y₁,i,0}
      (J.expansion t₀ c₀ π))
    (hl : ∀ b : T.U, (B.Y b.val).V ⊆ finitePlacesIn T.S ∧
      ∀ p ∉ finitePlacesIn T.S, (T.B.target b).K p = (B.Y b.val).U.K p)
    (h : T.active = T.fixedLabels) : T.SphericalSupport := by
  let R := M.factors
  refine (M.discrete R.haar R.spherical R.pure R.copy (F := F) (L := L) (a := a)).2 J t₀ c₀ π T ?_
  refine ⟨hcov, fun b _ => (R.haar (T.B.target b) (hc b.val)).1, fun b _ => (hl b).1,
    fun b _ => (hl b).2, ?_⟩
  intro l he
  have hv := ((R.copy (J.stage l.1).D (B.M l.1.val).T.transfer.val t₀ c₀ (hcov l.1) l.2
    (π l).val (π l).property).2 (T.B.target ⟨l.1.val,he⟩) T.B.infinity
      (hl ⟨l.1.val,he⟩).2 (hl ⟨l.1.val,he⟩).1).1
  exact (Set.ext_iff.mp h l).trans ⟨fun ⟨_, hf⟩ => hv.mpr hf, fun hh => ⟨he, hv.mp hh⟩⟩

end
end FamilyTraces

open FamilyTraces in
theorem familyCofinal : FamilyCofinalStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁} := by
  intro M hs ha F _ _ K _ _ _ A N Z E W _ _ L a B P C' J e t₀ c₀ U₀ cov he
    V _ G R _ ψ p q X Q hc hcov π T
  let Y := CriticalPlace.atMember hs ha J.system e.val Q (fun _ => 1)
  constructor
  · apply cofinalOfFactors B J.datum J.ell J.σ Y T M ∅
    exact fun T _ => ordinarySupport J t₀ c₀ π M hc hcov T
  intro b U W' _ L' R' _ ψ' p' X' x D hG hu
  let := J.finiteType b
  let R₀ := M.factors
  obtain ⟨π',V₀,hπ',_,hsph⟩ := M.companion R₀.haar M.uniform R₀.discrete R₀.spherical
    R₀.pure R₀.copy T b U D hG (hc b) hu
  refine ⟨π',hπ',?_⟩
  intro T'
  apply cofinalOfFactors B J.datum J.ell J.σ Y T' M V₀
  intro O hV hl h
  have heq : (FamilyCompanion.ordinary T b U D π' hs X' x O).active =
      (FamilyCompanion.ordinary T b U D π' hs X' x O).fixedLabels := by
    ext l
    change Sum.inl l ∈ O.active ↔ _
    rw [h]
    rfl
  have ho := ordinarySupport J t₀ c₀ π M hc hcov _ hl heq
  refine (hsph hs X' x O ho ?_).1
  intro hb
  refine ⟨hV,(hl ⟨b,hb⟩).2,?_⟩
  rintro l ⟨v,hv,hfix⟩
  obtain ⟨f,hf⟩ := (hπ' l).2
  rw [h]
  obtain ⟨z,hz⟩ := f.surjective v
  refine ⟨hb, z, ?_, ?_⟩
  · exact fun he => hv (hz.symm.trans ((congrArg f he).trans (map_zero f)))
  intro g hg
  apply f.injective
  exact (hf g z).trans ((congrArg (D.π l g) hz).trans ((hfix g hg).trans hz.symm))

end Langlands.Stabilization.StandardModel
