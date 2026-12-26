import Langlands.Stabilization.StandardModel.ExceptionalExpansion

/-! # Adjoining the exceptional character sum on the original families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Global Global.HeckeData

universe u v w i r m k z b y

open ExceptionalLevi ExceptionalFamilies FamilyCompanion

namespace ExceptionalExpansion

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,i,r} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,m} C}
    (E : FamilySystem.Expansion.{w,i,r,0,0,m,m,k,z} A Q.spectral) (e : A.E)

section
variable (T : CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))
    (B : T.Decomposition.{z,b})

private def block (l : B.I) (f : A.Test e) : (B.W l) →L[ℂ] (B.W l) :=
  orthogonalCompression (B.W l) (orthogonalCompression T.negative (T.induction.act f))

private theorem block_value (l : B.I) (f : A.Test e) (x : B.W l) :
    (block E e T B l f x).val.val = T.induction.act f x.val.val := by
  let := (E.volume e).measurable
  let P := T.negative.subtypeL ∘L (B.W l).subtypeL ∘L
    (B.W l).orthogonalProjectionOnto ∘L T.negative.orthogonalProjectionOnto
  have h (g) : P (T.induction.π g x.val.val) = T.induction.π g x.val.val := by
    rw [← B.intertwines l g x]
    simp [P]
  change P (T.induction.act f x.val.val) = T.induction.act f x.val.val
  rw [T.induction.integrated, ← P.integral_comp_comm (T.induction.integrable f x.val.val)]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul, h]

private theorem finite_hits (S : Submodule ℂ T.induction.V) [FiniteDimensional ℂ S] :
    {l : B.I | ∃ x : B.W l, x.val.val ∈ S ∧ x ≠ 0}.Finite := by
  let I := {l : B.I | ∃ x : B.W l, x.val.val ∈ S ∧ x ≠ 0}
  choose x hx hn using fun l : ↥I => (show ∃ x : B.W l.val, x.val.val ∈ S ∧ x ≠ 0 from l.property)
  let v : I → S := fun l => ⟨(x l).val.val, hx l⟩
  have hi : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro l he
      apply hn l
      exact Subtype.ext (Subtype.ext (congrArg (fun y : S => y.val) he))
    · intro l j hlj
      exact B.sum.OrthogonalFamily (fun h => hlj (Subtype.ext h)) (x l) (x j)
  exact hi.finite_of_isNoetherian

private theorem range_on_family (hfin : FiniteRange E e T) (d : A.FamilyBound) :
    ∃ S : Submodule ℂ T.induction.V, FiniteDimensional ℂ S ∧
      ∀ Y, d.Contains (E.families Y) → ∀ x, T.induction.act (member E e Y) x ∈ S := by
  by_cases he : e ∈ d.active
  · obtain ⟨S, hS, h⟩ := hfin (d.bound e he)
    exact ⟨S, hS, fun Y hY => h _ (hY.2 e he)⟩
  · let := (E.volume e).measurable
    refine ⟨⊥, inferInstance, ?_⟩
    intro Y hY x
    have hz : member E e Y = 0 := hY.1 e he
    rw [hz, T.induction.integrated]
    simp

private theorem trace_support (π : Models E e T B) (hfin : FiniteRange E e T)
    (d : A.FamilyBound) : ∃ s : Finset B.I, ∀ Y, d.Contains (E.families Y) →
      ∀ l ∉ s, operatorTrace ((π.rep l).act (member E e Y)) = 0 := by
  obtain ⟨S, hS, h⟩ := range_on_family E e T hfin d
  have hf := finite_hits E e T B S
  refine ⟨hf.toFinset, fun Y hY l hl => ?_⟩
  have hz : block E e T B l (member E e Y) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change block E e T B l (member E e Y) x = 0
    by_contra hne
    apply hl
    refine hf.mem_toFinset.mpr ⟨_, ?_, hne⟩
    rw [block_value]
    exact h Y hY _
  rw [π.trace]
  exact (congrArg operatorTrace hz).trans operatorTrace_zero

end

private theorem onlyLeft {I J : Type*} (f : I ⊕ J → ℂ) (h : ∀ j, f (.inr j) = 0) :
    (∑' l, f (.inl l)) = ∑' l, f l := by
  apply Sum.inl_injective.tsum_eq
  rintro (l | j) hl
  · exact ⟨l, rfl⟩
  · exact (hl (h j)).elim

private theorem onlyRight {I J : Type*} (f : I ⊕ J → ℂ) (h : ∀ i, f (.inl i) = 0) :
    (∑' l, f (.inr l)) = ∑' l, f l := by
  apply Sum.inr_injective.tsum_eq
  rintro (i | l) hl
  · exact (hl (h i)).elim
  · exact ⟨l, rfl⟩

private theorem has_bound (Y : A.Fam) : ∃ d : A.FamilyBound, d.Contains Y := by
  have hf : Set.Finite {e | A.member e Y ≠ 0} := Y.property.1
  have h (e : A.E) : ∃ d : (A.H e).Bound, (A.H e).HasBound d (A.member e Y).val :=
    (A.member e Y).property.1.2.2.2
  choose b hb using h
  refine ⟨⟨hf.toFinset, fun e _ => b e⟩, ?_, fun e _ => hb e⟩
  intro e he
  exact not_ne_iff.mp (fun hn => he (hf.mem_toFinset.mpr hn))

variable (P : ExceptionalLevi.Packet.{y} C)
    (T : P.I → CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))
    (B : ∀ i, (T i).Decomposition.{z,b}) (c : ℚ)
    (hn : ∀ i, 0 ≤ scale P c i) (π : ∀ i, Models E e (T i) (B i))

private theorem active_on_family (ha : Active E e P T) (d : A.FamilyBound) :
    ∃ U : Finset P.I, ∀ Y, d.Contains (E.families Y) →
      ∀ i ∉ U, (T i).induction.act (member E e Y) = 0 := by
  by_cases he : e ∈ d.active
  · obtain ⟨U,hU⟩ := ha (d.bound e he)
    exact ⟨U, fun Y hY => hU _ (hY.2 e he)⟩
  · let := (E.volume e).measurable
    refine ⟨∅, ?_⟩
    intro Y hY i _
    have hzero : member E e Y = 0 := hY.1 e he
    apply ContinuousLinearMap.ext
    intro x
    rw [hzero, (T i).induction.integrated]
    simp

private theorem bounded (hE : E.Bounded) (ha : Active E e P T)
    (hf : ∀ i, FiniteRange E e (T i)) :
    (ExceptionalExpansion.expansion E e P T B c hn π).Bounded := by
  intro d
  obtain ⟨s, hs⟩ := hE d
  obtain ⟨U, hU⟩ := active_on_family E e P T ha d
  choose V hV using fun i => trace_support E e (T i) (B i) (π i) (hf i) d
  refine ⟨s.disjSum (U.sigma V), ?_⟩
  rintro Y hY (l | ⟨i,l⟩) hl
  · exact hs Y hY l (fun h => hl (Finset.inl_mem_disjSum.mpr h))
  · change ((scale P c i * (1 / 4) : ℝ) : ℂ) *
      operatorTrace (((π i).rep l).act (member E e Y)) = 0
    apply mul_eq_zero_of_right
    by_cases hi : i ∈ U
    · exact hV i Y hY l (fun h => hl (Finset.inr_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨hi,h⟩)))
    · rw [(π i).trace, hU Y hY i hi]
      simp [orthogonalCompression, operatorTrace_zero]

private theorem presents (hE : E.Presents)
    (hs : ∀ Y, HasSum (contribution P Q T (member E e) c Y) (correction Q c Y))
    (hπ : ∀ i f, HasSum (fun l => (1 / 4 : ℂ) * operatorTrace (((π i).rep l).act f))
      ((1 / 8 : ℂ) * ((T i).levi f - (T i).twisted f)))
    (hf : ∀ Y, (Function.support fun l =>
      (ExceptionalExpansion.expansion E e P T B c hn π).term l Y).Finite) :
    (ExceptionalExpansion.expansion E e P T B c hn π).Presents := by
  let H := ExceptionalExpansion.expansion E e P T B c hn π
  intro j Y
  cases j with
  | none =>
    have hfull : Summable (fun l => H.term l Y) := summable_of_hasFiniteSupport (hf Y)
    have hadd : HasSum (fun l : Σ i, (B i).I => H.term (.inr l) Y) (correction Q c Y) := by
      refine (hs Y).sigma_of_hasSum (fun i => ?_) (hfull.comp_injective Sum.inr_injective)
      have h := (hπ i (member E e Y)).mul_left (scale P c i : ℂ)
      refine h.congr_fun (fun l => ?_)
      change ((scale P c i * (1 / 4) : ℝ) : ℂ) *
        operatorTrace (((π i).rep l).act (member E e Y)) = _
      push_cast
      rw [mul_assoc]
    refine Eq.trans hadd.tsum_eq.symm (Eq.trans ?_ (onlyRight
      (fun l : E.I ⊕ (Σ i, (B i).I) => if H.part l = none then H.term l Y else 0) ?_))
    · exact tsum_congr fun l => (ite_eq_left (show H.part (.inr l) = none from rfl)).symm
    · intro l
      exact ite_eq_right (show H.part (.inl l) ≠ none from Option.some_ne_none _)
  | some j =>
    refine Eq.trans (hE j Y) (Eq.trans ?_ (onlyLeft
      (fun l : E.I ⊕ (Σ i, (B i).I) => if H.part l = some j then H.term l Y else 0) ?_))
    · apply tsum_congr
      intro l
      change _ = if some (E.part l) = some j then E.term l Y else 0
      by_cases hj : E.part l = j
      · exact (ite_eq_left hj).trans (ite_eq_left (congrArg some hj)).symm
      · exact (ite_eq_right hj).trans (ite_eq_right (fun h => hj (Option.some.inj h))).symm
    · intro l
      exact ite_eq_right (show H.part (.inr l) ≠ some j from (Option.some_ne_none _).symm)

end ExceptionalExpansion

open ExceptionalExpansion

set_option maxHeartbeats 600000 in
theorem exceptionalExpansion : ExceptionalExpansionStatement.{u,v,w,i,r,m,k,z,b,y} := by
  intro hl hc ht F _ _ G _ W _ _ D L a C A Q E e P T B c hp hE hb he ha hf
  obtain ⟨_,hn,h⟩ := hl P c hp
  have hs : Supported P Q T (member E e) := by
    intro Y
    obtain ⟨d, hd⟩ := has_bound (E.families Y)
    obtain ⟨U, hU⟩ := active_on_family E e P T ha d
    exact ⟨U,hU Y hd⟩
  choose rep hir htr using fun i => ((hc ht).1 (T i)).2 (B i)
  let π : ∀ i, Models E e (T i) (B i) := fun i => ⟨rep i,hir i,fun l f => (htr i f).1 l⟩
  let H := ExceptionalExpansion.expansion E e P T B c hn π
  have hbd := bounded E e P T B c hn π hb ha hf
  have hfin (Y : Q.Fam) : (Function.support fun l => H.term l Y).Finite := by
    obtain ⟨d, hd⟩ := has_bound (E.families Y)
    obtain ⟨U,hU⟩ := hbd d
    refine U.finite_toSet.subset ?_
    intro l hl
    by_contra hnot
    exact hl (hU Y hd l hnot)
  exact ⟨hn, π, presents E e P T B c hn π hE (h Q T _ he hs)
    (fun i f => (htr i f).2.2) hfin, hbd, hfin⟩

end Langlands.Stabilization.StandardModel
