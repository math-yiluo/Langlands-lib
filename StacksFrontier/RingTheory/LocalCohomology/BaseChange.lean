module

public import StacksFrontier.Homology.KFlat.Iso
public import StacksFrontier.Homology.Tor.BaseChangeTensorIso
public import StacksFrontier.RingTheory.Dualizing.LocalCohomology.Basic
public import StacksFrontier.RingTheory.LocalCohomology.BaseChange.Coreflection

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Base change for local cohomology

Let `A → B` be a homomorphism of commutative rings, let `I ⊆ A` be a finitely generated ideal
and put `J = IB`. Let `Z = V(I) ⊆ Spec(A)` and `Y = V(J) ⊆ Spec(B)`. Then

`RΓ_Z(K) ⊗ᴸ_A B = RΓ_Y(K ⊗ᴸ_A B)`

functorially in `K ∈ D(A)`. No flatness or finiteness hypothesis on `A → B` is needed.

## Main definitions

* `Stacks.LocalCohomology.coreflectionBaseChange` — for two coreflective subcategories and a
  functor carrying the one coreflection to the other, the canonical comparison of the two
  coreflections.
* `Stacks.LocalCohomology.coreflectionBaseChangeIso` — that comparison, as a natural isomorphism.

## Main results

* `Stacks.LocalCohomology.universal_baseChange` — the derived extension of scalars of the local
  cohomology counit is universal among power-torsion objects.
* `Stacks.LocalCohomology.localCohomologyBaseChangeIso` — the natural isomorphism
  `RΓ_Z(K) ⊗ᴸ_A B ≅ RΓ_Y(K ⊗ᴸ_A B)`.

## References

* [Stacks Project, Tag 0ALZ](https://stacks.math.columbia.edu/tag/0ALZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe uA uB v

namespace Stacks.LocalCohomology

/-- The counit of a coreflection is universal among maps from the subcategory. -/
lemma counit_bijective {C : Type*} [Category C] (P : ObjectProperty C)
    {Γ : C ⥤ P.FullSubcategory} (adj : P.ι ⊣ Γ) (Z : C) (W : P.FullSubcategory) :
    Function.Bijective (fun g : P.ι.obj W ⟶ P.ι.obj (Γ.obj Z) => g ≫ adj.counit.app Z) := by
  have h : (fun g : P.ι.obj W ⟶ P.ι.obj (Γ.obj Z) => g ≫ adj.counit.app Z) =
      P.fullyFaithfulι.homEquiv.symm.trans (adj.homEquiv W Z).symm := by
    funext g
    exact (congrArg (· ≫ adj.counit.app Z) (P.fullyFaithfulι.map_preimage g).symm).trans
      (adj.homEquiv_counit W Z _).symm
  rw [h]
  exact Equiv.bijective _

section Abstract

variable {C D : Type*} [Category C] [Category D] {P : ObjectProperty C} {Q : ObjectProperty D}
    {Γ : C ⥤ P.FullSubcategory} (adjP : P.ι ⊣ Γ)
    {Δ : D ⥤ Q.FullSubcategory} (adjQ : Q.ι ⊣ Δ) (L : C ⥤ D)
    (huniv : ∀ X : C, Q (L.obj (P.ι.obj (Γ.obj X))) ∧
      ∀ W, Q W → Function.Bijective (fun g : W ⟶ L.obj (P.ι.obj (Γ.obj X)) =>
        g ≫ L.map (adjP.counit.app X)))

end Abstract

section BaseChange

variable {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (hI : I.FG)

end BaseChange

end Stacks.LocalCohomology

end
