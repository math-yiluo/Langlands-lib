import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma

/-!
# Compatible neighbourhoods on paracompact Hausdorff spaces

This file proves the point-set step of the classical argument that, on a paracompact Hausdorff
space, a presheaf satisfying the gluing (but not necessarily the locality) axiom maps onto the
global sections of its sheafification (Bredon, *Sheaf Theory*, Chapter I, Theorem 6.2).

Suppose every point `x` of `X` carries an open neighbourhood `U x` and a datum `a x`, and suppose
that the data of two points agree near every point of the intersection of their neighbourhoods,
for an "agreement" relation `Agree O a b` on open sets `O` that is inherited by smaller sets.
Then `exists_compatible_nbhds` produces open neighbourhoods `W y ∋ y` and indices `j y` with
`W y ⊆ U (j y)` such that `a (j y)` and `a (j z)` agree on `W y` whenever `W y` meets `W z`.

The proof takes a locally finite open refinement `v` of `U` (`precise_refinement`), shrinks it to
`w` with `closure (w i) ⊆ v i` (`exists_iUnion_eq_closure_subset`), and chooses `W y` inside
`w (j y)` small enough to meet only those of the finitely many nearby sets `closure (w i)` that
contain `y`, and to lie in the agreement neighbourhoods of all pairs of them.
-/

open Set Filter Topology

namespace Langlands.Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {A : Type*}

/-- On a paracompact Hausdorff space, local data that agree locally on overlaps can be
replaced by data on smaller neighbourhoods that agree on each neighbourhood meeting another. -/
theorem exists_compatible_nbhds (Agree : Set X → A → A → Prop)
    (hanti : ∀ {O O' : Set X} {a b : A}, O' ⊆ O → Agree O a b → Agree O' a b)
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) (a : X → A)
    (H : ∀ x x' y, y ∈ U x → y ∈ U x' → ∃ O, IsOpen O ∧ y ∈ O ∧ Agree O (a x) (a x')) :
    ∃ (W : X → Set X) (j : X → X), (∀ y, IsOpen (W y)) ∧ (∀ y, y ∈ W y) ∧
      (∀ y, W y ⊆ U (j y)) ∧
      ∀ y z, (W y ∩ W z).Nonempty → Agree (W y) (a (j y)) (a (j z)) := by
  classical
  have H' : ∀ x x' y, ∃ O, IsOpen O ∧ y ∈ O ∧ (y ∈ U x → y ∈ U x' → Agree O (a x) (a x')) := by
    intro x x' y
    by_cases h : y ∈ U x ∧ y ∈ U x'
    · obtain ⟨O, hO, hyO, hA⟩ := H x x' y h.1 h.2
      exact ⟨O, hO, hyO, fun _ _ => hA⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose O hO hyO hA using H'
  have hcov : ⋃ x, U x = univ := eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxU x⟩
  obtain ⟨v, hvo, hvc, hvlf, hvU⟩ := precise_refinement U hU hcov
  obtain ⟨w, hwc, hwo, hwv⟩ :=
    exists_iUnion_eq_closure_subset hvo (fun x => hvlf.point_finite x) hvc
  have hlf : LocallyFinite fun i => closure (w i) := hvlf.subset hwv
  have hj : ∀ y, ∃ i, y ∈ w i := fun y => mem_iUnion.1 (hwc ▸ mem_univ y)
  choose j hj using hj
  have hclU : ∀ {i y}, y ∈ closure (w i) → y ∈ U i := fun h => hvU _ (hwv _ h)
  have key : ∀ y, ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ W ⊆ w (j y) ∧
      (∀ i, (W ∩ closure (w i)).Nonempty → y ∈ closure (w i)) ∧
      (∀ i i', y ∈ closure (w i) → y ∈ closure (w i') → W ⊆ O i i' y) := by
    intro y
    obtain ⟨N, hN, hfin⟩ := hlf y
    set I := {i | (closure (w i) ∩ N).Nonempty}
    have hyN : y ∈ N := mem_of_mem_nhds hN
    have hI : ∀ {i}, y ∈ closure (w i) → i ∈ I := fun h => ⟨y, h, hyN⟩
    have e1 : ∀ᶠ z in 𝓝 y, z ∈ N := hN
    have e2 : ∀ᶠ z in 𝓝 y, z ∈ w (j y) := (hwo _).mem_nhds (hj y)
    have e3 : ∀ᶠ z in 𝓝 y, ∀ i ∈ I, y ∉ closure (w i) → z ∉ closure (w i) := by
      refine (eventually_all_finite hfin).2 fun i _ => ?_
      by_cases h : y ∈ closure (w i)
      · exact Eventually.of_forall fun _ h' => (h' h).elim
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz _ using hz
    have e4 : ∀ᶠ z in 𝓝 y, ∀ i ∈ I, ∀ i' ∈ I, y ∈ closure (w i) → y ∈ closure (w i') →
        z ∈ O i i' y := by
      refine (eventually_all_finite hfin).2 fun i _ => ?_
      refine (eventually_all_finite hfin).2 fun i' _ => ?_
      filter_upwards [(hO i i' y).mem_nhds (hyO i i' y)] with z hz _ _ using hz
    obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
    refine ⟨W, hWo, hyW, fun z hz => (hW z hz).2.1, fun i ⟨z, hzW, hzi⟩ => ?_,
      fun i i' hi hi' z hz => (hW z hz).2.2.2 i (hI hi) i' (hI hi') hi hi'⟩
    by_contra h
    exact (hW z hzW).2.2.1 i ⟨z, hzi, (hW z hzW).1⟩ h hzi
  choose W hWo hyW hWw hWcl hWO using key
  refine ⟨W, j, hWo, hyW, fun y => (hWw y).trans ((subset_closure.trans (hwv _)).trans (hvU _)),
    fun y z ⟨p, hpy, hpz⟩ => ?_⟩
  have hyy : y ∈ closure (w (j y)) := subset_closure (hj y)
  have hyz : y ∈ closure (w (j z)) := hWcl y (j z) ⟨p, hpy, subset_closure (hWw z hpz)⟩
  exact hanti (hWO y _ _ hyy hyz) (hA _ _ y (hclU hyy) (hclU hyz))

end Langlands.Topology
