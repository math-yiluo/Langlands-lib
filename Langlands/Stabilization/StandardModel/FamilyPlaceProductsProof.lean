import Langlands.Stabilization.StandardModel.FamilyPlaceProducts

/-! # Uniformity of the critical-place product argument -/

noncomputable section
set_option autoImplicit false
open scoped Classical CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open Langlands.Endoscopy.Tempered Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel
open Global
universe u v i t r k y w b l m j n z d a₁ b₁ c₁ y₁ N g n₁

private theorem changeModels : FamilyPlace.ModelIndependence.{u,v,t,r,k,w,b,l,m,j,n,z,n₁} := by
  intro F _ _ G _ W _ _ D L a C A Q E e T V _ M R _ ψ p hs X x B π π' P h
  let H := FamilyCompanion.expansion E e T hs X x B π
  let H' := FamilyCompanion.expansion E e T hs X x B π'
  have hc : ∀ a : E.I ⊕ B.I, H'.character a = H.character a := by
    rintro (a | a)
    · rfl
    · funext Y
      exact (π'.trace a (FamilyCompanion.member E e Y)).trans (π.trace a _).symm
  have ht : ∀ a : E.I ⊕ B.I, H'.term a = H.term a := by
    intro a
    funext Y
    unfold FamilySystem.Expansion.term
    rw [hc]
    rfl
  change H'.Isolates P
  intro U a
  obtain ⟨O, ha⟩ := h U a
  refine ⟨{
    indices := O.indices
    S := O.S
    Rank := O.Rank
    order := O.order
    weight := O.weight
    probe := O.probe
    kills := O.kills
    outside := ?_
    terms := O.terms
    source := O.source
    n := O.n
    mult := O.mult
    entries := ?_
    positive := O.positive
    diagonal := O.diagonal
    triangular := O.triangular }, ha⟩
  · intro i hi j hj
    exact (congrArg (O.probe i).eval (ht j)).trans (O.outside i hi j hj)
  · intro i hi j hj
    exact (congrArg (O.probe i).eval (hc j)).trans (O.entries i hi j hj)

theorem familyPlaceProducts :
    FamilyPlaceProductsStatement.{u,v,i,t,r,k,y,w,b,l,m,j,n,z,d,a₁,b₁,c₁,y₁,N,g,n₁} := by
  refine ⟨changeModels, ?_⟩
  intro hp h hs ha W _ L R _ ψ F _ _ G _ D p q U _ _ M a A e X V B E hm hb hcov hstd
  have hi : ∀ ε, V.packet.Expansions ε → E.Isolates (V.expansion hs ha ε) := by
    intro ε _
    apply (hp h (CriticalPlace.atMember hs ha A e V ε) E hm hb ?_).1
    intro l
    obtain ⟨H, hl⟩ := hcov l
    exact ⟨⟨H.K, H.inputs, H.finite, H.place, H.model, H.orbit, H.leading,
      H.entry, H.supplement⟩, hl⟩
  have hint : ∀ T : Finset V.packet.T, ∀ τ ∈ T, ∃ f, ∀ ρ ∈ T,
      (V.packet.basis ρ).value f = if ρ = τ then 1 else 0 := by
    intro T τ _
    obtain ⟨_, Z, hZ⟩ := hstd T
    obtain ⟨f, hf⟩ := (h.standard h.separation h.interpolation Z).2.2
      (fun i => V.packet.basis i.val) hZ (fun i => if i.val = τ then 1 else 0)
    exact ⟨f, fun ρ hρ => hf ⟨ρ, hρ⟩⟩
  refine ⟨hi, hint, ?_⟩
  intro hplace hcrit htwo hl ht hc hd hr I _ S d₀ hg hx hv hπ hrel hf rot hk he hpres
  exact hplace hcrit htwo hl ht hc hd hr h.traces h.leading hs ha A e X V d₀ B E
    hg hx hv hπ hrel hf rot hk hm he hpres hb hi hint

end Langlands.Stabilization.StandardModel
