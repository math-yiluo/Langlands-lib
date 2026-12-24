import Langlands.Stabilization.Vanishing.RelevantTuples
import Langlands.Stabilization.Vanishing.TupleVanishingProof

/-! # Reduction to fibres with a matching tuple -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
  {R : GroupScheme (Spec (CommRingCat.of F))} {r : R ⟶ S.twist.star.G}
  {Λ T : Type*} [CommGroup T] {pos : Λ → T}
  {J : SourceTests S ζ V} {C : ZCover S} {A : Λ → InducedDatum J C}

namespace PlacedTuple.Restrictions

variable {M : PlacedTuple r V pos} (Y : M.Restrictions A)

theorem relevant (l : M.Image) (q p) (h : (Y.fibre l).L.Matches q p) (x : M.Fibre l) :
    (A x.val).group.IsRelevant := by
  intro v
  by_cases hv : v ∈ V
  · let i : V := ⟨v, hv⟩
    obtain ⟨y, hy⟩ := Y.images l x i (q i) (p i) (h i)
    exact ⟨y, (p i).1, (p i).2.val, hy⟩
  · exact (A x.val).outside v hv

theorem term_eq (d : Y.Forms) (l : M.Image) (x : M.Relevant A l) :
    Y.term d x.val.val = (Y.fibre l).evaluate (d l) x := by
  obtain ⟨⟨x, hx⟩, h⟩ := x
  subst l
  exact dite_eq_left h

theorem of_missing (x : Λ) (h : ¬ (Y.fibre (M.label x)).L.Corresponds) (d : Y.Forms) :
    Y.term d x = 0 := by
  unfold term
  split_ifs with hx
  · apply LinearMap.ext
    intro f
    exact (Y.fibre _).evaluate_zero h _ _ f
  · rfl

private theorem no_match (l : M.Image) (h : ¬ ∃ q p, (Y.fibre l).L.Matches q p)
    (x : M.Fibre l) (d : Y.Forms) (f : J.Test) : Y.term d x.val f = 0 := by
  by_cases hx : (A x.val).group.IsRelevant
  · let u : M.Relevant A l := ⟨x, hx⟩
    let B := Y.fibre l
    have hz (q p) : (B.X u).factor q p = 0 := by
      by_contra hn
      exact h ⟨q, p, ((B.X u).support q p).mp hn⟩
    have hw : (⟨(B.X u).transfer J f, B.mem u f⟩ : B.W) = 0 := by
      apply Subtype.ext
      change (B.X u).transfer J f = 0
      funext q
      simp [Restriction.transfer, hz]
    rw [Y.term_eq d l u]
    exact (congrArg (d l) hw).trans (map_zero _)
  · simp only [term, dite_eq_right hx, LinearMap.zero_apply]

theorem sum_zero (hr : IsLeviIn r) (missing : ¬ ComesFrom S.twist r) (hs : M.Active)
    (shift : M.A.quotient →* T) (rep : M.OnRepresentatives shift) [Fintype M.A.quotient]
    (l : M.Image) (x : M.A.quotient → Λ) (hx : ∀ a, M.label (x a) = l)
    (hp : ∀ a, pos (x a) = pos (x 1) * shift a) (d : Y.Forms) (f : J.Test) :
    ∑ a, Y.term d (x a) f = 0 := by
  by_cases h : ∃ q p, (Y.fibre l).L.Matches q p
  · obtain ⟨q, p, hm⟩ := h
    let u : M.A.quotient → M.Relevant A l := fun a =>
      ⟨⟨x a, hx a⟩, Y.relevant l q p hm _⟩
    have hc := orbitCancellation r hr missing (Finset.nonempty_coe_sort.mp inferInstance)
      M.A M.q M.sc.c (M.sc.splits hs) M.arith (fun y : M.Relevant A l => pos y.val.val)
      shift (Y.fibre l) C (Y.comparison shift rep l ⟨u 1⟩)
    rw [Finset.sum_congr rfl (fun a _ => LinearMap.congr_fun (Y.term_eq d l (u a)) f)]
    exact hc.2.2 u hp (d l) f
  · exact Finset.sum_eq_zero fun a _ => Y.no_match l h ⟨x a, hx a⟩ d f

end PlacedTuple.Restrictions

end Langlands.Stabilization.Vanishing

namespace Langlands.Stabilization.Vanishing

/-! The main theorem is stated outside the scope of the section variables
above, with the binders and universe names of `RelevantTuplesStatement`
in their order. -/

theorem relevantTuples.{u_3, u_4} {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)} [Nonempty ↥V]
    {R : GroupScheme (Spec (CommRingCat.of F))} (r : R ⟶ S.twist.star.G)
    (hr : IsLeviIn r) (missing : ¬ ComesFrom S.twist r)
    {Λ : Type u_3} {T : Type u_4} [CommGroup T] (pos : Λ → T) (M : PlacedTuple r V pos) (hs : M.Active)
    {J : SourceTests S ζ V} {C : ZCover S} {A : Λ → InducedDatum J C}
    (Y : M.Restrictions A) : RelevantTuplesStatement r hr missing pos M hs Y :=
  ⟨Y.relevant, Y.of_missing, M.reduce hs (fun d x f => Y.term d x f) (Y.sum_zero hr missing hs)⟩

end Langlands.Stabilization.Vanishing
