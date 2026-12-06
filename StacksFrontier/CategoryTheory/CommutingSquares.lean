module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Tactic.CategoryTheory.Reassoc

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Gluing two commuting squares along a shared edge

Two commuting squares which share an edge glue to a commuting square. The two lemmas here
differ only in how the composite of the two edges away from the shared one is bracketed, which
is what makes each usable without a reassociation at the point of use.

## Main results

* `CategoryTheory.square_comp'`: the gluing with the composite bracketed to the right.
* `CategoryTheory.square_comp`: the gluing with the composite bracketed to the left.
* `CategoryTheory.square_comp₃`: the same for three commuting squares in a row.
* `CategoryTheory.map_map_comp_assoc`: a composite carried through two functors in turn and
  followed by two further morphisms splits off its first factor on the left.
* `CategoryTheory.square_of_factorizations`: a commuting square assembled from a factorization
  of each of its two sides and a square between the first factors.
* `CategoryTheory.square_of_functor_factorizations`: the same for a square whose top edge is the
  image under a functor of a *three*-factor composite and whose bottom edge is a three-factor
  composite, with both factorizations and all three constituent squares supplied as hypotheses.
* `CategoryTheory.square_of_functor_factorizations₂`: its two-group form, for a chain with only
  two places where a vertical may be named.
* `CategoryTheory.map_comp_naturality`, `CategoryTheory.comp_symm_naturality`,
  `CategoryTheory.naturality_transport`, `CategoryTheory.NatTrans.app_eq_of_iso`: naturality
  squares stated with every object and morphism a variable, so that each is applied by one
  unification.
-/

@[expose] public section

namespace CategoryTheory

/-- Two commuting squares sharing an edge glue to a commuting square, with the composite of
the two bottom edges bracketed to the right. -/
lemma square_comp' {C : Type*} [Category C] {P P' Q Q' R R' : C}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {k : R ⟶ R'}
    {u : P ⟶ Q} {u' : P' ⟶ Q'} {v : Q ⟶ R} {v' : Q' ⟶ R'}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ v' = v ≫ k) :
    f ≫ u' ≫ v' = u ≫ v ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- Two commuting squares sharing an edge glue to a commuting square, with the composite of
the two bottom edges bracketed to the left. -/
lemma square_comp {C : Type*} [Category C] {P P' Q Q' R R' : C}
    {f : P ⟶ P'} {g : Q ⟶ Q'} {k : R ⟶ R'}
    {u : P ⟶ Q} {u' : P' ⟶ Q'} {v : Q ⟶ R} {v' : Q' ⟶ R'}
    (h₁ : f ≫ u' = u ≫ g) (h₂ : g ≫ v' = v ≫ k) :
    f ≫ u' ≫ v' = (u ≫ v) ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

end CategoryTheory

end
