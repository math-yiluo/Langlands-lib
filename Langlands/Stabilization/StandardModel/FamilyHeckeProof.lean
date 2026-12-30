import Langlands.Stabilization.StandardModel.FamilyHecke

/-! # Probes for realizations of the discrete and companion traces -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.Stabilization.StandardModel
open Global Endoscopy.Generic Endoscopy.Tempered

universe u i w v r t l k y d a₁ b₁ c₁ y₁ t₁ g

section
variable {hs : FinitePlaceProductStatement} {ha : AdjointSignStatement.{v,r,0}}
    {F : Type} [Field F] [NumberField F]
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {V : Type v} [Group V] {M : MatrixLGroup V} {R : Type r} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F} {q : Place F}

private theorem changeAction
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a} {e : A.E}
    {X : ComponentForms ψ (A.H e) (A.σ e) p} (Q : CriticalPlace.{v,r,t,l,k,y} X q)
    {B : SpectralSide.{0,0,i,i} (X.terms hs ha)}
    (T : FamilySystem.Expansion.{w,i,0,0,0,i,i,i,0} A B)
    (π : ∀ j : T.I, TestAction.{0} (T.volume (T.coord (T.part j)))
      ((A.H (T.coord (T.part j))).symmetric (A.σ (T.coord (T.part j)))))
    (irr : ∀ j, IsTopologicallyIrreducible (π j).π)
    (hπ : ∀ j f, operatorTrace ((π j).act f) = operatorTrace ((T.rep j).act f)) :
    let T' := { T with rep := π, irreducible := irr }
    (T.Presents → T'.Presents) ∧ (T.Bounded → T'.Bounded) ∧
    (FamilyProbes hs ha (A := A) (e := e) Q T → FamilyProbes hs ha (A := A) (e := e) Q T') := by
  intro T'
  have hc : ∀ j : T.I, T'.character j = T.character j := fun j => funext fun _ => hπ j _
  have ht : ∀ j : T.I, T'.term j = T.term j := by
    intro j
    funext x
    unfold FamilySystem.Expansion.term
    rw [hc]
  refine ⟨?_,?_,?_⟩
  · intro h j x
    apply (h j x).trans
    apply tsum_congr
    intro l
    rw [ht]
  · intro h b
    obtain ⟨S,hS⟩ := h b
    refine ⟨S,fun x hx j hj => ?_⟩
    rw [ht]
    exact hS x hx j hj
  · intro h
    refine ⟨h.embeds,?_,h.interpolation,h.supplementary,h.weights⟩
    intro ε U a
    obtain ⟨O,ha⟩ := h.isolates ε U a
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
      triangular := O.triangular },ha⟩
    · intro i hi j hj
      exact (congrArg (O.probe i).eval (ht j)).trans (O.outside i hi j hj)
    · intro i hi j hj
      exact (congrArg (O.probe i).eval (hc j)).trans (O.entries i hi j hj)

private theorem probes
    (aux : FamilyHeckeLemmas.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g})
    {Z : HeckeStage F} {I : Type i} (H : HeckeSystem Z I) (datum : I → EndoscopicDatum L a)
    (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G)
    (e : I) {X : ComponentForms ψ (H.Y e).D (σ e) p} (Q : CriticalPlace.{v,r,t,l,k,y} X q)
    {B : SpectralSide.{0,0,i,i} (X.terms hs ha)}
    (T : FamilySystem.Expansion.{w,i,0,0,0,i,i,i,0} (H.family datum ell σ) B)
    (hH : H.Admissible) (he : Function.Surjective ((H.family datum ell σ).member e))
    (hm : ∀ x, B.member x = (H.family datum ell σ).member e (T.families x))
    (hp : T.Presents) (hb : T.Bounded)
    (hind : FamilySystem.AtPlace.Inducing.{w,i,0,0,0,0,t,l,k,y,y₁,t₁,g}
      (CriticalPlace.atMember hs ha (H.family datum ell σ) e Q (fun _ => 1)))
    (hrows : H.CofinalRows.{w,i,0,0,i,i,0,0,t,l,k,i,0,y,d,a₁,b₁,c₁,y₁,t₁} datum ell σ
      (CriticalPlace.atMember hs ha (H.family datum ell σ) e Q (fun _ => 1)) T) :
    FamilyProbes hs ha (A := H.family datum ell σ) (e := e) Q T := by
  let A := H.family datum ell σ
  have h := aux.hecke aux.localize H datum ell σ (CriticalPlace.atMember hs ha A e Q (fun _ => 1))
    T hH hrows hind
  have result := fun ε : Q.packet.Pi → Q.packet.R →* ℂˣ =>
    aux.products aux.supplementary (CriticalPlace.atMember hs ha A e Q ε) T hm hb (by
      intro j
      obtain ⟨K,_,hj⟩ := h.1 j ∅
      exact ⟨⟨K.K,K.inputs,K.finite,K.place,K.model,K.orbit,K.leading,K.entry,K.supplement⟩,hj⟩)
  have main := fun ε => (result ε).2 he hp h.2
  refine ⟨(main (fun _ => 1)).1,fun ε => (result ε).1,?_,fun ε => (main ε).2.1,
    fun ε => (main ε).2.2⟩
  intro S τ _
  obtain ⟨_,Z,hZ⟩ := h.2 S
  obtain ⟨f,hf⟩ := (aux.supplementary.standard aux.supplementary.separation
    aux.supplementary.interpolation Z).2.2 (fun i => Q.packet.basis i.val) hZ
      (fun i => if i.val = τ then 1 else 0)
  exact ⟨f,fun ρ hρ => hf ⟨ρ,hρ⟩⟩

end

open FamilyTraces

set_option maxHeartbeats 800000 in
theorem familyHecke : FamilyHeckeStatement.{u,i,w,v,r,t,l,k,y,d,a₁,b₁,c₁,y₁,t₁,g} := by
  intro aux hs ha F _ _ K _ _ _ A N Z E W _ _ L a B P C' J e t₀ c₀ U₀ cov res he
    V _ M R _ ψ p q X Q hadm hsym hspec Y hind
  have htr := aux.traces aux.family aux.levels aux.projection aux.weights aux.multiplicity
    aux.supplementary.leading aux.supplementary.positive J t₀ c₀ U₀ cov hadm hsym
      (res.traceable t₀ c₀) (res.bounded t₀ c₀ hspec)
  intro π T
  have ht := htr.2.2 hs ha e.val he X π
  have hord : ∀ π' : J.Models t₀ c₀, ∀ j : J.Index t₀ c₀, ∀ f,
      operatorTrace (((π' j).val).act f) = operatorTrace (((π j).val).act f) :=
    fun π' j f => ((π' j).property.2.2 f).trans ((π j).property.2.2 f).symm
  constructor
  · intro hrows π'
    let T' := expansion J t₀ c₀ U₀ hs ha e.val he X cov π'
    have h := probes (hs := hs) (ha := ha) (X := X) aux B J.datum J.ell J.σ e.val Q T hadm he (fun _ => rfl)
      ht.2.1 ht.2.2.1 hind hrows
    exact (changeAction (hs := hs) (ha := ha) (A := J.system) (e := e.val)
      (X := X) Q T T'.rep T'.irreducible (hord π')).2.2 h
  · intro v₀ Uᵥ Wᵥ _ Lᵥ Rᵥ _ ψᵥ pᵥ Xᵥ xᵥ Bᵥ πᵥ hlifts hrange hlevi htwist hrows π' T' πᵥ'
    obtain ⟨_,_,_,_,π₀,hp,hb⟩ := aux.companion aux.negative aux.hilbert T v₀ Uᵥ hs Xᵥ xᵥ Bᵥ
      ht.2.1 ht.2.2.1 (htr.1 v₀ hlifts) hrange hlevi htwist
    let S₀ := FamilyCompanion.expansion T v₀ Uᵥ hs Xᵥ xᵥ Bᵥ π₀
    let S := FamilyCompanion.expansion T v₀ Uᵥ hs Xᵥ xᵥ Bᵥ πᵥ
    let S' := FamilyCompanion.expansion T' v₀ Uᵥ hs Xᵥ xᵥ Bᵥ πᵥ'
    have hchange := changeAction (hs := hs) (ha := ha) (A := J.system) (e := e.val)
      (X := X) Q S₀ S.rep S.irreducible (by
      rintro (j|j) f
      · rfl
      · exact (πᵥ.trace j f).trans (π₀.trace j f).symm)
    have h := probes (hs := hs) (ha := ha) (X := X) aux B J.datum J.ell J.σ e.val Q S hadm he (fun _ => rfl)
      (hchange.1 hp) (hchange.2.1 hb) hind hrows
    refine (changeAction (hs := hs) (ha := ha) (A := J.system) (e := e.val)
      (X := X) Q S S'.rep S'.irreducible ?_).2.2 h
    rintro (j|j) f
    · exact hord π' j f
    · exact (πᵥ'.trace j f).trans (πᵥ.trace j f).symm

end Langlands.Stabilization.StandardModel
