module

public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianBaseChangeMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Functoriality of the degreewise map on bounded below homotopy categories

`Stacks.Cohomology.BaseChange.mapPlus` applies a natural transformation `τ : E ⟶ H` of
additive functors degreewise on bounded below homotopy categories. This file equips it with
the functoriality it needs in order to descend an identity between underived base change
maps to the derived ones: it is compatible with identities, composition and whiskering, and
it is compatible with `CategoryTheory.Functor.mapHomotopyCategoryPlusCompIso`, the
comparison between the degreewise image of a composite of additive functors and the
composite of the degreewise images.

The main result is the degreewise image of a *pasting identity*. Writing a commutative
square of additive functors as a transformation `τ : P ⋙ U ⟶ V ⋙ P'`, a horizontal pasting
of two such squares expresses the square of the outer rectangle in terms of the squares of
the two factors, read through comparisons `U₁ ⋙ U₂ ≅ U` and `V₁ ⋙ V₂ ≅ V` of the two
composite horizontal legs. `Stacks.Cohomology.BaseChange.mapSquarePlus_paste_app` says that
the degreewise image of such an identity is the pasting of the degreewise images, the two
leg comparisons being replaced by their images under
`CategoryTheory.Functor.mapHomotopyCategoryPlusCompIso`.

## Main definitions

* `Stacks.Cohomology.BaseChange.mapPlusIso`: the degreewise image of an isomorphism of
  additive functors.
* `Stacks.Cohomology.BaseChange.mapSquarePlus`: the degreewise image of a square
  `τ : F ⋙ G ⟶ G' ⋙ F'`, as a transformation between the composites of the degreewise
  images. This is the normalized form in which a square enters
  `Stacks.Cohomology.BaseChange.onHomotopy`.

## Main results

* `Stacks.Cohomology.BaseChange.mapPlus_id` and
  `Stacks.Cohomology.BaseChange.mapPlus_comp`: `mapPlus` is functorial.
* `Stacks.Cohomology.BaseChange.mapPlus_whiskerLeft_app`,
  `Stacks.Cohomology.BaseChange.mapPlus_whiskerRight_app`,
  `Stacks.Cohomology.BaseChange.mapSquarePlus_whiskerLeft` and
  `Stacks.Cohomology.BaseChange.mapSquarePlus_whiskerRight`: `mapPlus` of a whiskering is
  the whiskering of `mapPlus`, degreewise and in conjugated form.
* `Stacks.Cohomology.BaseChange.mapHomotopyCategoryPlusCompIso_hom_app_hom`: the comparison
  `CategoryTheory.Functor.mapHomotopyCategoryPlusCompIso e` is, degreewise, `mapPlus e.hom`.
* `Stacks.Cohomology.BaseChange.paste_mapHomologicalComplex_app` and
  `Stacks.Cohomology.BaseChange.paste_mapHomotopyCategory_app`: the pasting identity applied
  degreewise to a complex, resp. to an object of the homotopy category.
* `Stacks.Cohomology.BaseChange.mapPlus_paste_app` and
  `Stacks.Cohomology.BaseChange.mapSquarePlus_paste_app`: **the degreewise image of a
  pasting identity is the pasting of the degreewise images**, for `mapPlus` and for
  `mapSquarePlus`.

## Implementation notes

*Why there are cancellation lemmas rather than identities.* For additive `F : A ⥤ B` and
`G : B ⥤ C`, the two functors `(F ⋙ G).mapHomotopyCategoryPlus` and
`F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus` are not equal — the induced functor
on the homotopy category is a `CategoryTheory.Quotient.lift`, and a composite of lifts is
not a lift of a composite — but they agree on *objects*, definitionally. Hence
`CategoryTheory.Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))` has identity
components, yet the equation `component = 𝟙` cannot be used to rewrite: replacing a
component by `𝟙 X` forces the two ends of the surrounding composite to be the *same*
object, where they are merely definitionally equal, and the surrounding term stops being
type-correct. The usable form is therefore the four cancellation lemmas
`mapHomotopyCategoryPlusCompIso_refl_hom_comp` and friends, which rewrite a whole composite
and so keep the ambient term type-correct.

*Why the pasting identity is proved at three levels.* The hypothesis of the pasting law is
an identity of components of underived natural transformations, one for each *object* of the
source category. Turning it into an identity of maps of complexes is the business of
`paste_mapHomologicalComplex_app`, where `HomologicalComplex.Hom.ext` reduces to the
object-level hypothesis in each degree; `paste_mapHomotopyCategory_app` pushes that through
the quotient by homotopy, and `mapSquarePlus_paste_app` through the inclusion of the bounded
below subcategory. Each level is a separate declaration so that no single elaboration has to
traverse all three.

*Everything is generic.* No statement here mentions sheaves. The intended instances are the
small étale and the topological base change maps, whose concrete coefficient categories make
even `simp` on these rearrangements expensive; stated on variables they are cheap.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)

Tags covered: none.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Stacks.Cohomology.BaseChange

/-! ### `mapPlus` is functorial -/

section Functoriality

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- The component of `mapPlus τ`, as a morphism of the ambient homotopy category. -/
theorem mapPlus_app_hom {E H : A ⥤ B} [E.Additive] [H.Additive] (τ : E ⟶ H)
    (K : HomotopyCategory.Plus A) :
    ((mapPlus τ).app K).hom =
      (NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)).app K.obj := rfl

/-- `mapPlus` takes the identity to the identity. -/
theorem mapPlus_id (E : A ⥤ B) [E.Additive] :
    mapPlus (𝟙 E) = 𝟙 E.mapHomotopyCategoryPlus := by
  ext K
  rw [mapPlus_app_hom, NatTrans.mapHomotopyCategory_id]
  rfl

/-- `mapPlus` is compatible with composition. -/
theorem mapPlus_comp {E H I : A ⥤ B} [E.Additive] [H.Additive] [I.Additive]
    (τ : E ⟶ H) (τ' : H ⟶ I) :
    mapPlus (τ ≫ τ') = mapPlus τ ≫ mapPlus τ' := by
  ext K
  rw [mapPlus_app_hom, NatTrans.mapHomotopyCategory_comp]
  rfl

/-- The degreewise image of an isomorphism of additive functors. -/
def mapPlusIso {E H : A ⥤ B} [E.Additive] [H.Additive] (e : E ≅ H) :
    E.mapHomotopyCategoryPlus ≅ H.mapHomotopyCategoryPlus where
  hom := mapPlus e.hom
  inv := mapPlus e.inv
  hom_inv_id := by rw [← mapPlus_comp, e.hom_inv_id, mapPlus_id]
  inv_hom_id := by rw [← mapPlus_comp, e.inv_hom_id, mapPlus_id]

end Functoriality

/-! ### Compatibility with the comparison for a composite -/

section CompIso

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

variable {F : A ⥤ B} {G : B ⥤ C} [F.Additive] [G.Additive]
  {K : HomotopyCategory.Plus A}

end CompIso

/-! ### Whiskering -/

section Whisker

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

end Whisker

/-! ### The degreewise image of a square -/

section Square

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]

end Square

section SquareWhisker

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]

end SquareWhisker

/-! ### The pasting identity, degreewise -/

section PasteComplexes

variable {A₀ A₁ A₂ B₀ B₁ B₂ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₂]
  [Category* B₀] [Category* B₁] [Category* B₂]
  [Preadditive A₀] [Preadditive A₁] [Preadditive A₂]
  [Preadditive B₀] [Preadditive B₁] [Preadditive B₂]
  {P₀ : A₀ ⥤ B₀} {P₁ : A₁ ⥤ B₁} {P₂ : A₂ ⥤ B₂}
  {U₁ : B₀ ⥤ B₁} {U₂ : B₁ ⥤ B₂} {U : B₀ ⥤ B₂}
  {V₁ : A₀ ⥤ A₁} {V₂ : A₁ ⥤ A₂} {V : A₀ ⥤ A₂}
  [P₀.Additive] [P₁.Additive] [P₂.Additive]
  [U₁.Additive] [U₂.Additive] [U.Additive]
  [V₁.Additive] [V₂.Additive] [V.Additive]
  (cU : U₁ ⋙ U₂ ≅ U) (cV : V₁ ⋙ V₂ ≅ V)
  (τ : P₀ ⋙ U ⟶ V ⋙ P₂) (τ₁ : P₀ ⋙ U₁ ⟶ V₁ ⋙ P₁) (τ₂ : P₁ ⋙ U₂ ⟶ V₂ ⋙ P₂)

end PasteComplexes

section PastePlus

variable {A₀ A₁ A₂ B₀ B₁ B₂ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₂]
  [Category* B₀] [Category* B₁] [Category* B₂]
  [Abelian A₀] [Abelian A₁] [Abelian A₂]
  [Abelian B₀] [Abelian B₁] [Abelian B₂]
  (P₀ : A₀ ⥤ B₀) (P₁ : A₁ ⥤ B₁) (P₂ : A₂ ⥤ B₂)
  (U₁ : B₀ ⥤ B₁) (U₂ : B₁ ⥤ B₂) (U : B₀ ⥤ B₂)
  (V₁ : A₀ ⥤ A₁) (V₂ : A₁ ⥤ A₂) (V : A₀ ⥤ A₂)
  [P₀.Additive] [P₁.Additive] [P₂.Additive]
  [U₁.Additive] [U₂.Additive] [U.Additive]
  [V₁.Additive] [V₂.Additive] [V.Additive]
  (cU : U₁ ⋙ U₂ ≅ U) (cV : V₁ ⋙ V₂ ≅ V)
  (τ : P₀ ⋙ U ⟶ V ⋙ P₂) (τ₁ : P₀ ⋙ U₁ ⟶ V₁ ⋙ P₁) (τ₂ : P₁ ⋙ U₂ ⟶ V₂ ⋙ P₂)

end PastePlus

end Stacks.Cohomology.BaseChange

end
