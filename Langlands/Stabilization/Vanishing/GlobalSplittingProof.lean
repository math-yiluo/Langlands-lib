import Langlands.Stabilization.Vanishing.GlobalSplitting
import Langlands.Stabilization.Vanishing.IteratedSplittingProof
import Langlands.Stabilization.Vanishing.RelevantTuplesProof
import Langlands.Stabilization.Vanishing.OrbitClosureProof

/-! # Proof of global stable splitting and rearrangement -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

section Auxiliary

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {D : LeviDatum ζ V r} {J : SourceTests S ζ V} {C : ZCover S}
  {P : Marking D J C} {α : Type} {B : StableInduction P α}

private theorem restrict_sum {I : Type} [Fintype I] (w f : I → ℂ) :
    ∑ i, w i * f i = ∑ i : {i // w i ≠ 0}, w i.val * f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => w i ≠ 0) (fun i => w i * f i)]
  have h : ∑ i : {i // ¬ w i ≠ 0}, w i.val * f i.val = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [not_not.mp i.property, zero_mul]
  rw [h, add_zero]

namespace StableSplitting
variable (L : StableSplitting B)

theorem active (i : L.Supported) : (L.tuple i.val).Active :=
  (iteratedSplitting L.chain).2 i.val i.property _ (L.coordinates i.val)

private theorem onProducts (a : α) (x : P.params.Lift) (f : J.Factors) :
    B.summand a x (J.product f) =
      ∑ i, L.chain.weight i * L.term i a x (J.product f) := by
  by_cases h : (P.family x).group.IsRelevant
  · rw [← L.start a x h f, (iteratedSplitting L.chain).1 _ (L.split a x h f)]
    exact Finset.sum_congr rfl fun i _ => by rw [L.finish a x h f i, L.descent a x h f i]
  · have hz : B.summand a x = 0 := by
      by_cases hx : x ∈ P.support <;> simp [StableInduction.summand, hx, h]
    have ht (i) : L.term i a x = 0 := by
      exact dite_eq_right h
    simp only [hz, ht, LinearMap.zero_apply, mul_zero, Finset.sum_const_zero]

theorem expand (a : α) (x : P.params.Lift) (f : J.Test) :
    B.summand a x f = ∑ i, L.chain.weight i * L.term i a x f := by
  have e : B.summand a x = ∑ i, L.chain.weight i • L.term i a x := by
    apply sub_eq_zero.mp
    apply L.determines
    · exact L.continuous.sub_mem (L.top_mem a x) (L.continuous.sum_mem fun i _ =>
        L.continuous.smul_mem _ (L.term_mem i a x))
    · intro g
      rw [LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply]
      exact L.onProducts a x g
  rw [e, LinearMap.sum_apply]
  rfl

end StableSplitting

end Auxiliary

theorem globalSplitting {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (missing : ¬ ComesFrom S.twist r) {D : LeviDatum ζ V r} {J : SourceTests S ζ V}
    {C : ZCover S} {P : Marking D J C} {α : Type} (B : StableInduction P α)
    (L : StableSplitting B) : GlobalSplittingStatement r missing B L := by
  refine ⟨L.active, L.expand, ?_⟩
  have cancel (i : L.Supported) := (relevantTuples r D.levi missing P.pos
    (L.tuple i.val) (L.active i) (L.rows i.val)).2.2
  let : ∀ i : L.Supported, Finite (L.tuple i.val).A.quotient := fun i => (cancel i).1
  choose shift hshift hcancel using fun i => (cancel i).2
  obtain ⟨U, hU, closed, exchange⟩ := orbitClosure P.pos (fun _ _ => Subtype.ext)
    (fun i : L.Supported => (L.tuple i.val).A.quotient) shift P.support
  refine ⟨U, hU, ?_, ?_⟩
  · intro i
    exact ⟨(cancel i).1, shift i, hshift i, closed i,
      fun a f => hcancel i U (closed i) (L.distributions i.val a) f⟩
  · intro a f
    rw [StableInduction.total, LinearMap.sum_apply]
    apply exchange (fun x => B.summand a x f) (fun i => L.chain.weight i.val)
      (fun i x => L.term i.val a x f)
    · intro x hx
      simp [StableInduction.summand, hx]
    · exact fun x => (L.expand a x f).trans (restrict_sum L.chain.weight (fun i => L.term i a x f))

end Langlands.Stabilization.Vanishing
