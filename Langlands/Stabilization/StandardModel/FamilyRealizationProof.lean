import Langlands.Stabilization.StandardModel.FamilyRealization

/-! # From finite-level admissibility to the two supplementary comparisons -/
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered
open Endoscopy.Tempered.WeakGlobalization Coefficient Global.HeckeData ParameterImage
open FamilyTraces Langlands.Analysis

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g b z h

set_option maxHeartbeats 2400000 in
theorem familyRealization : FamilyRealizationStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g,b,z,h} := by
  intro compare realize decompose aux hs ha F _ _ K _ _ _ A N Z E W _ _ L a B P C' J e t₀ c₀ U₀ cov res
    V _ M R _ ψ p q X Q I _ S δ hadm hsym hZ hX blocks hspec hcenter coverage red ordinary invol
    hg hx hQ hπ hε hf rot hk Y places U series
  have lift (j : J.simple) : J.system.Lifts j.val ∧ Function.Surjective (J.system.member j.val) := by
    obtain ⟨T, data, localData⟩ := blocks j
    have hj := aux.joint aux.jointLemmas J hadm hsym hZ hX j T data localData
    exact ⟨hj.1, hj.2.1⟩
  have sep (j : E) := aux.separation (B.Y j).D (J.σ j) (red j) (hcenter j) (ordinary j) (invol j)
  have hv := aux.localVanishing aux.nonzero aux.occurrence aux.detection aux.vanishing
    aux.vanishingLemmas hs ha J e t₀ c₀ U₀ cov res X Q hadm hsym (lift e).1 hspec hcenter
    coverage sep places U series
  obtain ⟨he, ε, hrel, ready, doubled⟩ := compare aux hs ha J e t₀ c₀ U₀ cov res X Q δ
    hadm hsym hZ hX blocks hspec hcenter coverage red ordinary invol hg hx hQ hπ hε hf rot hk
    places U series
  let H := families J t₀ c₀ U₀ hs ha e.val he X
  let lem := aux.vanishingLemmas.hecke
  have htr := lem.traces lem.family lem.levels lem.projection lem.weights lem.multiplicity
    lem.supplementary.leading lem.supplementary.positive J t₀ c₀ U₀ cov hadm hsym
    (res.traceable t₀ c₀) (res.bounded t₀ c₀ hspec)
  obtain ⟨π⟩ := htr.2.1
  let T := expansion J t₀ c₀ U₀ hs ha e.val he X cov π
  obtain ⟨_, presents, bounded, _, lhs, _⟩ := htr.2.2 hs ha e.val he X π
  refine ⟨he, ε, hrel, ready, lhs, ?_, ?_⟩
  · intro S d hd hid
    exact hv.1 S d hd (fun A f g h => (lhs A).symm.trans (hid A f g h))
  intro j 𝓗 _ _ _ π₀ R₀ hR hc cont inner adm
  obtain ⟨C⟩ := realize (σ := J.σ j.val) (J.volume j.val) π₀ (hcenter j.val) cont adm
  let Uᵥ := C.companion R₀ hR hc
  obtain ⟨K₀, _, hj, _⟩ := places j.val ∅
  obtain ⟨D⟩ := (decompose aux.nonzero (K₀.B.target ⟨j.val,hj⟩) (M := J.volume j.val)
    (hcenter j.val) (sep j.val)).2 Uᵥ inner
  refine ⟨C, ?_⟩
  intro _Uᵥ Wᵥ _ Lᵥ Rᵥ _ ψᵥ pᵥ Xᵥ levi twisted
  obtain ⟨surj, _, readyV⟩ := doubled j Uᵥ Xᵥ D inner C.bounded levi twisted
  obtain ⟨_, _, forms, add, _⟩ := lem.companion lem.negative lem.hilbert T j.val Uᵥ hs Xᵥ 1 D
    presents bounded surj C.bounded levi twisted
  let memberV := J.system.member j.val
  let side := H.spectralWith (DoubledFamilies.extra H (Xᵥ.terms hs ha) memberV Uᵥ.levi)
  have total (A : J.system.Fam) : side.lhs A = (∑' j, J.traced t₀ c₀ j A) +
      (1 / 8 : ℂ) * (Uᵥ.levi (memberV A) - Uᵥ.twisted (memberV A)) := by
    refine (add A).2.trans ?_
    exact congrArg₂ (· + ·) (lhs A) (congrArg
      (fun z => (1 / 8 : ℂ) * (Uᵥ.levi (memberV A) - z)) (forms (memberV A)).2)
  refine ⟨surj, forms, readyV, total, ?_⟩
  intro S d hd hid
  obtain ⟨discrete, coeff, _, neg, ident, equal⟩ := hv.2 j.val Uᵥ Xᵥ 1 D (red j.val) inner
    (lift j).1 C.bounded levi twisted S d hd (fun A f g h => (total A).symm.trans (hid A f g h))
  exact ⟨discrete, coeff, neg, ident, equal⟩

end Langlands.Stabilization.StandardModel
