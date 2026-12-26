import Langlands.Stabilization.StandardModel.FamilyCompanion

/-! # The companion character expansion on compatible families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Global Global.HeckeData

universe u v w i r m j k z b

namespace FamilyCompanion

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type w} [Group W] [TopologicalSpace W]
    {D : HeckeData F G} {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {C : ComponentTerms.{0,0}} {A : FamilySystem.{w,i,r} D L a}
    {Q : MokSummed.GlobalFamilies.{0,0,m,j} C}
    (E : FamilySystem.Expansion.{w,i,r,0,0,m,j,k,z} A Q.spectral) (e : A.E)
    (T : CompanionAction.{z} (E.volume e) ((A.H e).symmetric (A.σ e)))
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

variable {V : Type u} [Group V] {M : MatrixLGroup V} {R : Type v} [Group R]
    {ψ : ParameterImage M R} {p : FinitePlace F}
    (hs : FinitePlaceProductStatement) (X : ComponentForms ψ (A.H e) (A.σ e) p)
    (x : ψ.Components) (π : Models E e T B)

private theorem bounded (hE : E.Bounded) (hfin : FiniteRange E e T) :
    (expansion E e T hs X x B π).Bounded := by
  intro d
  obtain ⟨s, hs'⟩ := hE d
  obtain ⟨t, ht⟩ := trace_support E e T B π hfin d
  refine ⟨s.disjSum t, ?_⟩
  rintro Y hY (l | l) hl
  · exact hs' Y hY l (fun h => hl (Finset.inl_mem_disjSum.mpr h))
  · change ((1 / 4 : ℝ) : ℂ) * operatorTrace ((π.rep l).act (member E e Y)) = 0
    rw [ht Y hY l (fun h => hl (Finset.inr_mem_disjSum.mpr h)), mul_zero]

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

private theorem presents (hE : E.Presents)
    (h : ∀ Y, extra E e T hs X x Y =
      ∑' l, (1 / 4 : ℂ) * operatorTrace ((π.rep l).act (member E e Y))) :
    (expansion E e T hs X x B π).Presents := by
  let H := expansion E e T hs X x B π
  intro j Y
  cases j with
  | none =>
    refine Eq.trans (h Y) (Eq.trans ?_ (onlyRight
      (fun l : E.I ⊕ B.I => if H.part l = none then H.term l Y else 0) ?_))
    · apply tsum_congr
      intro l
      rw [ite_eq_left (show H.part (.inr l) = none from rfl)]
      change (1 / 4 : ℂ) * _ = ((1 / 4 : ℝ) : ℂ) * operatorTrace ((π.rep l).act (member E e Y))
      norm_num
    · intro l
      exact ite_eq_right (show H.part (.inl l) ≠ none from Option.some_ne_none _)
  | some j =>
    refine Eq.trans (hE j Y) (Eq.trans ?_ (onlyLeft
      (fun l : E.I ⊕ B.I => if H.part l = some j then H.term l Y else 0) ?_))
    · apply tsum_congr
      intro l
      change _ = if some (E.part l) = some j then E.term l Y else 0
      by_cases hj : E.part l = j
      · exact (ite_eq_left hj).trans (ite_eq_left (congrArg some hj)).symm
      · exact (ite_eq_right hj).trans (ite_eq_right (fun h => hj (Option.some.inj h))).symm
    · intro l
      exact ite_eq_right (show H.part (.inr l) ≠ some j from (Option.some_ne_none _).symm)

end FamilyCompanion

open FamilyCompanion

theorem familyCompanion : FamilyCompanionStatement.{u,v,w,i,r,m,j,k,z,b} := by
  intro hc h F _ _ G _ W _ _ D L a C A Q E e T V _ M R _ ψ p hs X x B hE hb he hfin hL hR
  have hi := (hc h).2 hs X x T hL hR
  obtain ⟨rep, hir, htr⟩ := ((hc h).1 T).2 B
  let π : Models E e T B := ⟨rep, hir, fun l f => (htr f).1 l⟩
  refine ⟨he.comp E.families.surjective, Q.embeds, fun f => ⟨(hi f).1, (hi f).2.1⟩,
    fun Y => ⟨?_, ?_⟩, π, presents E e T B hs X x π hE ?_, bounded E e T B hs X x π hb hfin⟩
  · change extra E e T hs X x Y = _
    unfold extra
    rw [← (hi _).1]
    exact (hi _).2.2
  · exact (Fintype.sum_option (fun i : Option Q.Gs =>
      (Q.spectralWith (extra E e T hs X x)).piece i Y)).trans (add_comm _ _)
  · intro Y
    unfold extra
    rw [(hi _).2.1]
    exact (htr _).2.2.tsum_eq.symm

end Langlands.Stabilization.StandardModel
