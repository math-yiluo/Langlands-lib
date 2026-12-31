import Langlands.Stabilization.StandardModel.FamilyVanishing

/-! # Empty fibres and triviality of the companion involution -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered FamilyTraces Global.HeckeData Langlands.Archimedean
universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g

private theorem emptyNegative {H : Type} [Group H] [TopologicalSpace H] {M : HaarData H}
    {Q : Submodule ℂ (H → ℂ)} (T : CompanionAction.{0} M Q)
    (D : T.Decomposition.{0,i}) (empty : IsEmpty D.I) :
    T.negative = ⊥ ∧ T.R = 1 ∧ ∀ f, T.levi f = T.twisted f := by
  have neg : T.negative = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => ?_
    have h : (⟨x, hx⟩ : T.negative) = 0 :=
      D.sum.linearIsometryEquiv.injective (lp.ext (funext fun j => empty.false j |>.elim))
    exact congrArg Subtype.val h
  have invol : T.R = 1 := by
    ext x
    have hx : T.R x - x ∈ T.negative := by
      change T.R (T.R x - x) + (T.R x - x) = 0
      rw [map_sub, T.involution, sub_add_sub_cancel, sub_self]
    rw [neg, Submodule.mem_bot] at hx
    exact sub_eq_zero.mp hx
  refine ⟨neg, invol, fun f => ?_⟩
  rw [CompanionAction.twisted, invol]
  rfl

set_option maxHeartbeats 1400000 in
theorem familyVanishing : FamilyVanishingStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g} := by
  intro aux hs ha F _ _ K _ _ _ A N Z E W _ _ L a B P C' J e t₀ c₀ U₀ cov res
    V _ M R _ ψ p q X Q hadm hsym lifts hspec hcenter coverage Y U series
  have hT := res.traceable t₀ c₀
  have htr := aux.hecke.traces aux.hecke.family aux.hecke.levels aux.hecke.projection
    aux.hecke.weights aux.hecke.multiplicity aux.hecke.supplementary.leading
    aux.hecke.supplementary.positive J t₀ c₀ U₀ cov hadm hsym hT (res.bounded t₀ c₀ hspec)
  have he := htr.1 e.val lifts
  refine ⟨he, htr.2.1, ?_⟩
  intro π T
  obtain ⟨_, presents, bounded, _, lhs, pos⟩ := htr.2.2 hs ha e.val he X π
  have cofinal := aux.cofinal aux.factors hs ha J e t₀ c₀ U₀ cov he X Q hcenter coverage π
  have probes := aux.probes aux.hecke hs ha J e t₀ c₀ U₀ cov res he X Q hadm hsym hspec
    (aux.inducing Y U series) π
  have discrete (zero : ∀ j, T.c j = 0) (j : J.simple) : J.fibre t₀ c₀ j = ∅ ∧
      ∀ f, operatorTrace ((J.stage j).D.operator (B.M j.val).T.transfer.val t₀ c₀ f) = 0 := by
    have hempty : J.fibre t₀ c₀ j = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      let l : J.Index t₀ c₀ := ⟨j, x, hx⟩
      exact (pos (res.finiteMultiplicity t₀ c₀) l).ne' (zero l)
    refine ⟨hempty, fun f => ?_⟩
    have hsum := ((aux.hecke.multiplicity (J.stage j).D (B.M j.val).T.transfer.val t₀ c₀).2.1
      f (hT j f)).2
    have : IsEmpty ↥(J.fibre t₀ c₀ j) := Set.isEmpty_coe_sort.2 hempty
    exact hsum.unique hasSum_empty
  constructor
  · intro places
    have all := probes.1 (cofinal.1 places)
    refine ⟨all, ?_⟩
    intro S d hd hid
    have zero := (all π).weights (fun _ => 1) S d hd
      (fun A f g h => (lhs A).trans (hid A f g h))
    have vanish := (all π).supplementary (fun _ => 1) S d hd
      (fun A f g h => (lhs A).trans (hid A f g h))
    exact ⟨discrete zero, vanish.2, trivial⟩
  · intro b Uᵥ Wᵥ _ Lᵥ Rᵥ _ ψᵥ pᵥ Xᵥ xᵥ D red inner lift range levi twisted
    obtain ⟨πᵥ, onSummands, rows⟩ := cofinal.2 b Uᵥ Xᵥ xᵥ D red inner
    refine ⟨πᵥ, onSummands, ?_⟩
    intro Tᵥ places
    have all := probes.2 b Uᵥ Xᵥ xᵥ D πᵥ lift range levi twisted (rows places)
    refine ⟨all, ?_⟩
    obtain ⟨_, _, forms, add, _⟩ := aux.hecke.companion aux.hecke.negative aux.hecke.hilbert
      T b Uᵥ hs Xᵥ xᵥ D presents bounded (htr.1 b lift) range levi twisted
    let H := families J t₀ c₀ U₀ hs ha e.val he X
    let side := H.spectralWith (FamilyCompanion.extra T b Uᵥ hs Xᵥ xᵥ)
    have total (A : J.system.Fam) : side.lhs A = (∑' j, J.traced t₀ c₀ j A) +
        (1 / 8 : ℂ) * (Uᵥ.levi (J.system.member b A) - Uᵥ.twisted (J.system.member b A)) := by
      refine (add A).2.trans ?_
      exact congrArg₂ (· + ·) (lhs A) (congrArg
        (fun z => (1 / 8 : ℂ) * (Uᵥ.levi (J.system.member b A) - z))
        (forms (J.system.member b A)).2)
    intro S d hd hid
    have zero := (all π πᵥ).weights (fun _ => 1) S d hd
      (fun A f g h => (total A).trans (hid A f g h))
    have vanish := (all π πᵥ).supplementary (fun _ => 1) S d hd
      (fun A f g h => (total A).trans (hid A f g h))
    have empty : IsEmpty D.I := by
      constructor
      intro j
      have h : (1 / 4 : ℝ) = 0 := zero (.inr j)
      norm_num at h
    obtain ⟨neg, invol, chars⟩ := emptyNegative Uᵥ D empty
    refine ⟨discrete (fun j => zero (.inl j)), vanish.2, empty, neg, invol, ?_⟩
    intro f
    exact (forms f).1.trans ((chars f).trans (forms f).2.symm)

end Langlands.Stabilization.StandardModel
