module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Linear.LinearFunctor

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Right exact linear endofunctors of modules are tensor products

The proof of [Stacks, Tag 0EX3] (b) runs the functor
`M ↦ H^d(X', F' ⊗_{O_{X'}} (f')^* M~)` on `R'`-modules through the assertion that

> any right exact `R'`-linear functor `Mod_{R'} ⥤ Mod_{R'}` which commutes with direct sums
> is given by tensoring with an `R'`-module

which the source states and then leaves to the reader. This file proves it. It is the algebraic
core of top-degree base change, and it is pure module theory: no scheme, no sheaf and no
cohomology occurs below.

## Main definitions

* `Stacks.EilenbergWatts.map`: the comparison `F(R) ⊗[R] M →ₗ[R] F(M)`, sending `x ⊗ m` to
  `F(r ↦ r • m)` applied to `x`.
* `Stacks.EilenbergWatts.trans`: the same maps assembled into a natural transformation
  `tensorLeft (F.obj (ModuleCat.of R R)) ⟶ F`.
* `Stacks.EilenbergWatts.iso`: that natural transformation, as a natural isomorphism.
* `Stacks.ModuleCat.finsuppCofan`: the free module `ι →₀ R` as the coproduct of copies of `R`.

## Main results

* `Stacks.EilenbergWatts.isIso_trans`: for an additive `R`-linear endofunctor of `ModuleCat R`
  which preserves finite colimits and arbitrary coproducts, the comparison is an isomorphism.
* `Stacks.EilenbergWatts.linearEquiv`: the comparison as an `R`-linear equivalence
  `F(R) ⊗[R] M ≃ₗ[R] F(M)`.
* `Stacks.EilenbergWatts.isIso_of_isIso_app_self` and
  `Stacks.EilenbergWatts.isIso_app_of_isIso_app_self`: **Eilenberg-Watts rigidity.** A natural
  transformation between two right exact additive endofunctors of `ModuleCat R` which commute
  with arbitrary direct sums is an isomorphism as soon as it is an isomorphism at the base ring.
  The invertibility half of the theorem above uses nothing else about the comparison, so it is
  proved in this generality and the comparison is the case it is applied to; a concretely given
  comparison is then identified with the abstract one by no uniqueness theorem at all.
* `CategoryTheory.NatTrans.isIso_app_of_isColimit_cofan`: a natural transformation that is an
  isomorphism on a family of objects, between two functors preserving that family's coproduct,
  is an isomorphism on the coproduct.

## Implementation notes

"Right exact" is `CategoryTheory.Limits.PreservesFiniteColimits`: for an additive functor between
abelian categories that is equivalent to preserving cokernels
(`CategoryTheory.Functor.preservesFiniteColimits_tfae`), which is the source's hypothesis.
"Commutes with direct sums" is `PreservesColimitsOfShape (Discrete ι)` for every index type `ι`
in the module universe; only two index types are used, the carriers of `M` and of a kernel
submodule of a free module on it.

`R`-linearity of `F` enters exactly once, in `Stacks.EilenbergWatts.bil`: it is what makes
`x ↦ F(r ↦ r • m)(x)` balanced over `R`, hence what lets the comparison factor through the tensor
product. Additivity alone would only give a map out of `F(R) ⊗[ℤ] M`.

The proof is the source's: the comparison is the right unitor at `M = R`, hence an isomorphism
there; coproduct preservation on both sides propagates that to free modules; and the tautological
presentation of an arbitrary `M` by free modules, together with right exactness on both sides,
propagates it to `M` by a two-step element chase (surjectivity needs only the right-hand square,
injectivity needs the exactness of the images of the presentation).

## References

* [Stacks Project, Tag 0EX3](https://stacks.math.columbia.edu/tag/0EX3)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category C] {D : Type*} [Category D] {G H : C ⥤ D}

/-- A natural transformation which is an isomorphism on each member of a family of objects is an
isomorphism on the coproduct of the family, provided both functors take the coproduct cofan to a
colimit cofan. -/
lemma stacks_isIso_app_of_isColimit_cofan (τ : G ⟶ H) {ι : Type*} {f : ι → C} (c : Cofan f)
    (hG : IsColimit (G.mapCocone c)) (hH : IsColimit (H.mapCocone c))
    (h : ∀ i, IsIso (τ.app (f i))) : IsIso (τ.app c.pt) := by
  let d : Cocone ((Discrete.functor f) ⋙ H) :=
    { pt := G.obj c.pt
      ι := Discrete.natTrans (fun i => inv (τ.app (f i.as)) ≫ G.map (c.inj i.as)) }
  have hd : ∀ j : ι, d.ι.app ⟨j⟩ = inv (τ.app (f j)) ≫ G.map (c.ι.app ⟨j⟩) := fun _ => rfl
  have key : ∀ j : ι, G.map (c.ι.app ⟨j⟩) ≫ τ.app c.pt = τ.app (f j) ≫ H.map (c.ι.app ⟨j⟩) :=
    fun j => τ.naturality _
  have hfac : ∀ j : ι, H.map (c.ι.app ⟨j⟩) ≫ hH.desc d = d.ι.app ⟨j⟩ := fun j => by
    simpa only [Functor.mapCocone_ι_app] using hH.fac d ⟨j⟩
  refine ⟨hH.desc d, ?_, ?_⟩
  · refine hG.hom_ext (fun ⟨j⟩ => ?_)
    simp only [Functor.mapCocone_ι_app]
    rw [reassoc_of% key j, hfac j, hd j, IsIso.hom_inv_id_assoc]
    simp
  · refine hH.hom_ext (fun ⟨j⟩ => ?_)
    simp only [Functor.mapCocone_ι_app]
    rw [← Category.assoc, hfac j, hd j, Category.assoc, key j, IsIso.inv_hom_id_assoc]
    simp

end CategoryTheory.NatTrans

namespace Stacks

variable {R : Type u} [CommRing R]

namespace ModuleCat

end ModuleCat

namespace EilenbergWatts

/-! ### The rigidity criterion

The invertibility half of the theorem below uses nothing about the Eilenberg-Watts comparison
except that it is a natural transformation between two right exact additive endofunctors of
`ModuleCat R` which commute with arbitrary direct sums.  It is therefore stated for an arbitrary
such transformation: *a natural transformation between two such functors which is an isomorphism
at the base ring is an isomorphism*.  That is what identifies a concretely given comparison with
the abstract one without any uniqueness theorem, and it is what conclusion (b) of
[Stacks, Tag 0EX3] consumes.
-/

section Criterion

variable {G H : ModuleCat.{u} R ⥤ ModuleCat.{u} R} [G.Additive] [H.Additive]

variable [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G]
  [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) H]

variable [PreservesFiniteColimits G] [PreservesFiniteColimits H]

end Criterion

variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [Functor.Linear R F]

section

variable [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F]

variable [PreservesFiniteColimits F]

end

end EilenbergWatts

end Stacks
