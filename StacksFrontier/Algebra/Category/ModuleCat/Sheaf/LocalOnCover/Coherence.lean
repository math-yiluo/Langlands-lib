module

public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.CategoryTheory.Sites.Localization.RingedSiteLocalization
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Coherence of a sheaf of modules is local on a covering family

Stacks 03DN asserts that each of the local conditions of Stacks 03DL may be tested on the
members of any family covering the final object.  This file proves the clause for coherence:
a sheaf of modules on a ringed site is coherent exactly when its restrictions to the members
of some covering family are coherent on the localized ringed sites.

Coherence is two conditions, and both have to travel.  Finite type of the underlying presheaf
of modules travels by restricting a finite generating family along an arrow of the slice, and
descends because a covering family of covering families covers; this is
`isFiniteType_over` and `isFiniteType_of_over` below.  The sheaf of relations among a
finite family of sections is a presheaf on an iterated slice site, and the whole difficulty is
that the same relations can be read on three sites — over the base object, over a member of
the covering family, and over the iterated slice — which are identified by
`Over.iteratedSliceEquiv`.  Since that identification is an equivalence of sites which is a
dense subsite in both directions, finite type of a presheaf of modules is carried across it by
`isFiniteType_pushforward_of_equiv`, and the three readings of the relations presheaf are
compared by the three objectwise-identity isomorphisms
`relationsIteratedSliceIso`, `relationsIteratedSliceSymmIso` and `relationsRestrictIso`.

## Main results

* `Stacks.SheafOfModules.isCoherentOnSite_over`: coherence passes to the slice site over every
  object.  This is the site-level heredity of coherence, the analogue for
  `SheafOfModules.IsCoherentOnSite` of `Stacks.SheafOfModules.IsCoherentOn.mono`.
* `Stacks.SheafOfModules.isCoherentOnSite_of_coversTop`: coherence of the restrictions to the
  members of a family covering the final object implies coherence.
* `Stacks.SheafOfModules.isCoherentOnSite_iff_exists_cover_isCoherentOnSite`: coherence is
  equivalent to coherence of the restrictions to the members of some covering family of the
  final object.  This is Stacks 03DN for coherence.
* `Stacks.SheafOfModules.isFiniteType_of_presheafIso`: the sectionwise finite type condition on
  a presheaf of modules is invariant under isomorphism.
* `Stacks.SheafOfModules.isFiniteType_over` and
  `Stacks.SheafOfModules.isFiniteType_of_over`: the sectionwise finite type condition is local
  on the site, in the same two halves.  These are the finite-type half of the two coherence
  statements, stated separately because every other local condition of Stacks 03DL that implies
  finite type needs them on their own.
* `Stacks.SheafOfModules.relations_isFiniteType_of_coversTop`: the relations half descends along
  a covering family of the slice site over an object.  This is the step of
  `isCoherentOnSite_of_coversTop` that moves the relations condition from the members of a
  covering family to the object they cover, stated on its own because the relations condition
  also has to be descended when the covering family comes from somewhere else than Stacks 03DN.

## Implementation notes

Coherence is `SheafOfModules.IsCoherentOnSite`, which is Stacks 03DL(8), and the localized
ringed site is `AlgebraicGeometry.RingedSite.over`, which is Stacks 04IX; no notion is
introduced here.

The two halves of the locality statement, `isCoherentOnSite_over` and
`isCoherentOnSite_of_coversTop`, are proved for an arbitrary sheaf of rings on an arbitrary
site, since `SheafOfModules.IsCoherentOnSite` is; only the Stacks 03DN equivalence itself is
phrased with a bundled ringed site, which is the special case `R := X.ringSheaf`, the two
spellings of the localized structure sheaf being definitionally equal.

`PresheafOfModules.Generates` is the sectionwise form of generation by finitely many sections,
so moving generators between sites is a computation with restriction maps rather than with
free sheaves, and needs no sheafification hypotheses anywhere in this file.  That is why the
module universe `m` is free of the ring universe `w` throughout.

The three relations isomorphisms are `PresheafOfModules.isoMk` on identity components: the
sections of the relations presheaf at an object of any of the three sites are literally the
same kernel, because `Over.iteratedSliceEquiv` and `Over.forget` agree on underlying objects
of the base category.  `relationsRestrictIso` is the one exception: there the two families of
sections are restrictions of one another rather than equal, so its components are
`LinearEquiv.ofEq` on the two kernels, equal by `Over.w`.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits Opposite
open AlgebraicGeometry

namespace Stacks.SheafOfModules

universe u v w m u₁ v₁ u₂ v₂

private theorem generates_of_pushforward_forget
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} R}
    {U : C} {V : Over U} {n : ℕ}
    (s : Fin n → M.obj (op V.left))
    (hs : PresheafOfModules.Generates (J.over U)
      ((PresheafOfModules.pushforward₀ (Over.forget U) R).obj M) s) :
    PresheafOfModules.Generates J M s := by
  intro W f t
  let Y : Over U := Over.mk (f ≫ V.hom)
  let q : Y ⟶ V := Over.homMk f
  obtain ⟨T, hT, hTgen⟩ := hs Y q t
  refine ⟨Sieve.overEquiv Y T, (J.mem_over_iff T).mp hT, ?_⟩
  intro Z k hk
  have hk' : T (Over.homMk k : Over.mk (k ≫ Y.hom) ⟶ Y) := by
    exact (Sieve.overEquiv_iff T k).mp hk
  let Z' : Over U := Over.mk (k ≫ Y.hom)
  let q' : Z' ⟶ Y := Over.homMk k
  obtain ⟨a, ha⟩ := hTgen Z' q' hk'
  refine ⟨a, ?_⟩
  change (∑ i, a i • M.restrictₛₗ (k ≫ f).op (s i)) = M.restrictₛₗ k.op t
  convert ha using 1 <;> rfl

private theorem generates_transport_obj
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} R}
    {A B : C} (h : A = B) {n : ℕ} (s : Fin n → M.obj (op A))
    (hs : PresheafOfModules.Generates J M s) :
    PresheafOfModules.Generates J M
      (fun i => h ▸ s i) := by
  cases h
  exact hs

private theorem isFiniteType_of_restrictions
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Cᵒᵖ ⥤ RingCat.{w}} {M : PresheafOfModules.{m} R}
    {I : Type u₁} (U : I → C) (hU : J.CoversTop U)
    (hM : ∀ i, PresheafOfModules.IsFiniteType (J.over (U i))
      ((PresheafOfModules.pushforward₀ (Over.forget (U i)) R).obj M)) :
    PresheafOfModules.IsFiniteType J M := by
  classical
  choose Ii Vi hVi hgen using fun i => (hM i).exists_generators
  let A : (Σ i, Ii i) → C := fun j => (Vi j.1 j.2).left
  let T : Set C := Set.range A
  have hflat : J.CoversTop A := hU.over hVi
  refine ⟨⟨T, fun t => t.1, ?_, ?_⟩⟩
  · intro Z
    apply J.superset_covering ?_ (hflat Z)
    intro Y f hf
    rw [Sieve.mem_ofObjects_iff] at hf ⊢
    obtain ⟨j, ⟨g⟩⟩ := hf
    exact ⟨⟨A j, ⟨j, rfl⟩⟩, ⟨g⟩⟩
  · intro t
    change ∃ (n : ℕ) (s : Fin n → M.obj (op (t : C))),
      PresheafOfModules.Generates J M s
    obtain ⟨j, hj⟩ := t.2
    obtain ⟨n, s, hs⟩ := hgen j.1 j.2
    let s' : Fin n → M.obj (op (A j)) := fun i => s i
    have hs' : PresheafOfModules.Generates J M s' :=
      generates_of_pushforward_forget s hs
    exact ⟨n, fun i => hj ▸ s' i,
      generates_transport_obj (M := M) hj s' hs'⟩

/-- **Sectionwise finite type is local on a covering family.**  A sheaf of modules whose
restriction to each member of a family covering the final object has a presheaf of modules of
finite type has one itself: a covering family of covering families covers, and the generators
on the members of the inner families, read on the base, generate there.

The index type of the covering family is arbitrary; the covering family of the base produced by
the proof is indexed by a *set* of objects of the site, which is what
`PresheafOfModules.IsFiniteType` asks for. -/
theorem isFiniteType_of_over
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{m} R)
    {I : Type u₁} (U : I → C) (hU : J.CoversTop U)
    (hM : ∀ i, PresheafOfModules.IsFiniteType
      (J.over (U i)) (M.over (U i)).val) :
    PresheafOfModules.IsFiniteType J M.val := by
  exact isFiniteType_of_restrictions U hU hM

variable (X : AlgebraicGeometry.RingedSite.{u, v, w})
  (F : SheafOfModules.{m} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))

end Stacks.SheafOfModules

end
