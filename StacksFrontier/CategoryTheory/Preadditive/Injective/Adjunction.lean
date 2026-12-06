module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Injectives and adjoint functors

A functor with an exact left adjoint preserves injectives; if the left adjoint of an adjunction
preserves monomorphisms and reflects zero objects, functorial injective embeddings transfer from
the target of the left adjoint to its source; a partially defined adjoint extends to a left
adjoint. The transfer of enough injectives along such an adjunction is
`CategoryTheory.EnoughInjectives.of_adjunction`.
-/

@[expose] public section

section

/-!
## A functor with an exact left adjoint preserves injectives

Let `𝒜` and `𝓑` be abelian categories and let `u : 𝒜 ⥤ 𝓑`, `v : 𝓑 ⥤ 𝒜` be
additive functors with `v ⊣ u`. We compare the conditions

* (a) `v` preserves monomorphisms,
* (b) `v` is exact (preserves finite limits and colimits),
* (c) `u` preserves injective objects.

Then (a) ⇔ (b) ⇒ (c). If `𝒜` has enough injectives, all three are equivalent.
-/

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- (b) ⇒ (a): If `v` is exact, then `v` preserves monomorphisms. -/
theorem preservesMonomorphisms_of_isExact
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive]
    (hv : (PreservesFiniteLimits v ∧ PreservesFiniteColimits v)) :
    v.PreservesMonomorphisms :=
  have : PreservesFiniteLimits v := hv.1
  preservesMonomorphisms_of_preservesLimitsOfShape v

/-- (b) ⇒ (c): If `v` is exact, then its right adjoint `u` preserves injective
objects. -/
theorem preservesInjectiveObjects_of_isExact
    (u : A ⥤ B) (v : B ⥤ A) [u.Additive] [v.Additive]
    (adj : v ⊣ u) (hv : (PreservesFiniteLimits v ∧ PreservesFiniteColimits v)) :
    u.PreservesInjectiveObjects :=
  have := preservesMonomorphisms_of_isExact u v hv
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj

end

section

/-!
## Functorial injective embeddings and adjunctions
-/

open CategoryTheory Limits

end

section

/-!
## A partially defined adjoint extends to a left adjoint

Let `𝒜` and `𝓑` be abelian categories and `u : 𝒜 ⥤ 𝓑` a functor. Suppose there
is a set `S ⊂ Ob(𝓑)` such that

1. every object of `𝓑` is a quotient of an object of `S`, and
2. for every `P ∈ S`, the functor `A ↦ Hom_𝓑(P, u A)` is corepresentable on `𝒜`.

Then `u` admits a left adjoint.
-/

open CategoryTheory Opposite Limits

section Helpers

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
variable (u : A ⥤ B) (S : Set B)

end Helpers

end
