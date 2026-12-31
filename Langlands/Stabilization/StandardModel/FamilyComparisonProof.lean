import Langlands.Stabilization.StandardModel.FamilyComparison

/-! # Passing supplementary vanishing to the two spectral sides -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered
open Endoscopy.Tempered.WeakGlobalization Coefficient Global.HeckeData ParameterImage
open FamilyTraces

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g b z h

set_option maxHeartbeats 2200000 in
theorem familyComparison : FamilyComparisonStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g,b,z,h} := by
  intro aux hs ha F _ _ K _ _ _ A N Z E W _ _ L a B P C' J e t₀ c₀ U₀ cov res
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
  obtain ⟨ε, hrel, hfac, hexp, htriv, hreg⟩ := aux.critical aux.products aux.lifted aux.linearity
    aux.components aux.signs aux.torus hs ha X Q δ hx hQ hπ hε hf rot hk
  have hgen := hx.2.2.2.1 hg
  have he := (lift e).2
  let H := families J t₀ c₀ U₀ hs ha e.val he X
  let lem := aux.vanishingLemmas.hecke
  have htr := lem.traces lem.family lem.levels lem.projection lem.weights lem.multiplicity
    lem.supplementary.leading lem.supplementary.positive J t₀ c₀ U₀ cov hadm hsym
    (res.traceable t₀ c₀) (res.bounded t₀ c₀ hspec)
  obtain ⟨π⟩ := htr.2.1
  let T := expansion J t₀ c₀ U₀ hs ha e.val he X cov π
  obtain ⟨_, presents, bounded, _, lhs, _⟩ := htr.2.2 hs ha e.val he X π
  have piece (j : ↥U₀) (A : J.system.Fam)
      (hz : ∀ f, operatorTrace ((J.stage j.val).D.operator (B.M j.val.val).T.transfer.val t₀ c₀ f) = 0) :
      H.spectral.piece j A = 0 := by
    change B.iota j.val.val * FamilyTraces.trace J t₀ c₀ j.val A = 0
    exact mul_eq_zero.mpr (.inr (hz (B.representatives J.datum J.ell J.σ A j.val.val)))
  refine ⟨he, ε, hrel, ⟨hgen, he, hfac, hexp, htriv, hreg, ?_⟩, ?_⟩
  · intro S d hd hid
    obtain ⟨discrete, coeff, _⟩ := hv.1 S d hd (fun A f g h => (lhs A).symm.trans (hid A f g h))
    exact ⟨fun j A => piece j A (discrete j.val).2, coeff⟩
  · intro j Uᵥ Wᵥ _ Lᵥ Rᵥ _ ψᵥ pᵥ Xᵥ D inner range levi twisted
    obtain ⟨hj, surj⟩ := lift j
    obtain ⟨_, _, forms, add, _⟩ := lem.companion lem.negative lem.hilbert
      T j.val Uᵥ hs Xᵥ 1 D presents bounded surj range levi twisted
    let memberV := J.system.member j.val
    let side := H.spectralWith (DoubledFamilies.extra H (Xᵥ.terms hs ha) memberV Uᵥ.levi)
    have total (A : J.system.Fam) : side.lhs A = (∑' j, J.traced t₀ c₀ j A) +
        (1 / 8 : ℂ) * (Uᵥ.levi (memberV A) - Uᵥ.twisted (memberV A)) := by
      refine (add A).2.trans ?_
      exact congrArg₂ (· + ·) (lhs A) (congrArg
        (fun z => (1 / 8 : ℂ) * (Uᵥ.levi (memberV A) - z)) (forms (memberV A)).2)
    refine ⟨surj, fun f => (forms f).1, hgen, he, hfac, hexp, htriv, hreg, ?_⟩
    intro S d hd hid
    obtain ⟨discrete, coeff, _, _, _, equal⟩ := hv.2 j.val Uᵥ Xᵥ 1 D (red j.val) inner hj range
      levi twisted S d hd (fun A f g h => (total A).symm.trans (hid A f g h))
    refine ⟨?_, coeff⟩
    intro k A
    cases k with
    | some i => exact piece i A (discrete i.val).2
    | none =>
      change (1 / 8 : ℂ) * (Uᵥ.levi (memberV A) - Xᵥ.op hs 1 (memberV A)) = 0
      exact mul_eq_zero.mpr (.inr (sub_eq_zero.mpr
        ((forms (memberV A)).1.symm.trans (equal (memberV A)))))

end Langlands.Stabilization.StandardModel
