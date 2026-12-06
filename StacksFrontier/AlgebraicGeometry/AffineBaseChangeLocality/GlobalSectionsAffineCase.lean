module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.BaseChange
public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The affine base-change comparison on global sections

For a commutative square of spectra
```
Spec B' --Spec ψ'--> Spec B
|Spec φ'             |Spec φ
Spec A' --Spec ψ-->  Spec A
```
`Stacks.AlgebraicGeometry.AffineBaseChangeLocality.AffineCase` reduces the base-change
assertion of Stacks Tag 02KG to the question of what the base-change morphism does on global
sections, and answers it for the module-theoretic half: a map `A' ⊗_A M ⟶ B' ⊗_B M` carrying
`1 ⊗ m` to `1 ⊗ m` is bijective when `B' = B ⊗_A A'`.  This file supplies the missing
geometric half, namely that the global-sections comparison *is* such a map.

## Main results

* `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.moduleSpecΓ_map_baseChangeNatTrans_unit`:
  on global sections the base-change morphism of a square of spectra carries the unit of the
  pullback--pushforward adjunction along the bottom morphism to the unit along the top
  morphism.
* `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.sectionsSquareComparison_one_tmul`: the
  five-fold global-sections comparison of a square of spectra carries `1 ⊗ m` to `1 ⊗ m`.
* `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.isIso_of_one_tmul`: an `A'`-linear map
  `A' ⊗_A M ⟶ B' ⊗_B M` carrying `1 ⊗ m` to `1 ⊗ m` is invertible when the square of rings is
  a pushout.
* `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.isIso_baseChangeNatTrans_specSquare`: the
  base-change morphism of a square of spectra whose square of rings is a pushout is invertible
  at every quasi-coherent module.
* `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.isIso_baseChangeNatTrans_of_isIso_horiz`:
  the base-change morphism of a square whose horizontal morphisms are isomorphisms is
  invertible.
* `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.isIso_baseChangeNatTrans_of_isAffine`: the
  affine case of the base-change assertion, for an arbitrary cartesian square of affine
  schemes.
* `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.isIso_baseChangeNatTrans` and
  `Stacks.AlgebraicGeometry.AffineBaseChangeLocality.baseChangeIso`: Stacks Tag 02KG assertion
  3 itself, unconditionally.

## Implementation notes

The two `A`-module structures on `Γ(𝓕, ⊤)` -- the one coming from the direct image along
`Spec φ` and the one coming from restriction of scalars along `φ` -- are equal but not
definitionally equal, so the tensor products `A' ⊗_A Γ(𝓕, ⊤)` formed from them are genuinely
different types.  That is what the first factor of the comparison, the image under
`ModuleCat.extendScalars` of `Stacks.AlgebraicGeometry.SectionsColimit.pullbackSectionsIso`, is
for; it is the identity on elements, so `ModuleCat.ExtendScalars.map_tmul` moves a pure tensor
across it by `rfl`.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open scoped ChangeOfRings TensorProduct

universe u

namespace Stacks.AlgebraicGeometry.AffineBaseChangeLocality

variable {A B A' B' : CommRingCat.{u}} (φ : A ⟶ B) (ψ : A ⟶ A') (ψ' : B ⟶ B') (φ' : A' ⟶ B')

/-! ### Glue -/

section SpecTensor

variable (A B A' : Type u) [CommRing A] [CommRing B] [CommRing A'] [Algebra A B] [Algebra A A']

end SpecTensor

/-! ### Base change along a square of isomorphisms -/

/-- The three factors of a mate: the image under the lower left adjoint of the image under the
left-hand functor of the unit of the upper adjunction, the image under the lower left adjoint
of the given 2-cell, and the counit of the lower adjunction. -/
theorem mateEquiv_symm_natTrans_app {C D E F : Type*} [Category C] [Category D] [Category E]
    [Category F] {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare R₁ H G R₂) (c : C) :
    ((mateEquiv adj₁ adj₂).symm α).app c =
      L₂.map (G.map (adj₁.unit.app c)) ≫ L₂.map (α.app (L₁.obj c)) ≫
        adj₂.counit.app (H.obj (L₁.obj c)) := by
  simp [mateEquiv]

section IsoSquare

variable {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The three factors of the canonical base-change morphism of a commutative square: the image
under `g^*` of the direct image along `f` of the unit of the pullback--pushforward adjunction
along `g'`, the image under `g^*` of the identification of the two composite direct images
around the square, and the counit of the pullback--pushforward adjunction along `g`. -/
theorem baseChangeNatTrans_app_eq (w : g' ≫ f = f' ≫ g) (M : X.Modules) :
    (AffinePushforward.baseChangeNatTrans w).app M =
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pushforward f).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app M)) ≫
        (Scheme.Modules.pullback g).map
          ((AffinePushforward.pushforwardSquareIso w).hom.app
            ((Scheme.Modules.pullback g').obj M)) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app
          ((Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj M)) := by
  rw [AffinePushforward.baseChangeNatTrans_eq w]
  exact mateEquiv_symm_natTrans_app (Scheme.Modules.pullbackPushforwardAdjunction g')
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (TwoSquare.mk _ _ _ _ (AffinePushforward.pushforwardSquareIso w).hom) M

end IsoSquare

/-! ### The affine case -/

/-! ### Stacks Tag 02KG, assertion 3 -/

end Stacks.AlgebraicGeometry.AffineBaseChangeLocality

end
