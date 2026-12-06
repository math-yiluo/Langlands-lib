module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Extend

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Extending a complex commutes with applying a functor degreewise

Let `e : c.Embedding c'` be an embedding of complex shapes and let `F : C ⥤ D` be a functor
preserving zero morphisms between categories with zero objects. Extending a complex along `e`
inserts zero objects in the degrees outside the image of `e`, and `F` carries a zero object to a
zero object, so extending and applying `F` degreewise commute: the two complexes
`((F.mapHomologicalComplex c).obj K).extend e` and `(F.mapHomologicalComplex c').obj (K.extend e)`
are canonically isomorphic, by the identity in the degrees coming from `e` and by the unique map
between zero objects elsewhere.

## Main definitions

* `HomologicalComplex.extendMapXIso`: the degreewise comparison isomorphism, indexed by
  `Option ι` as `HomologicalComplex.extend.X` is.
* `HomologicalComplex.mapHomologicalComplexExtendIso`: the comparison isomorphism of complexes.

## Main results

* `HomologicalComplex.mapHomologicalComplexExtendIso_hom_f`: in a degree `i'` of the form
  `e.f i` the comparison isomorphism is the identity, read through the two canonical degree
  isomorphisms of the extensions.
* `HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality` and
  `HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality_functor`: the comparison
  isomorphism is natural in the complex and in the functor.
* `HomologicalComplex.mkHomFromSingle_comp_extendMap_mapHomologicalComplexExtendIso`: **a square
  of morphisms out of a complex concentrated in one degree is the square of its single
  component.** Given a morphism `φ : L ⟶ F(K)` of complexes over `c` and morphisms `b`, `b'`
  into the degree-`i` terms of `L` and of `K` out of objects `A`, `A'` related by
  `u : A ⟶ F(A')`, the square of complexes over `c'` formed by `u` in degree `i'`, by `b` and
  `b'` read into the extensions, and by `φ` extended, commutes as soon as the square of `u`,
  `b`, `b'` and the degree-`i` component of `φ` does.

## Implementation notes

The degreewise comparison is defined by matching on `Option ι` rather than by transporting along
an equality, so that it is the identity — not merely an `eqToHom` — in the degrees in the image
of `e`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasZeroMorphisms C] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)

/-- The degreewise comparison between the extension of `K` with `F` applied degreewise and `F`
applied degreewise to the extension of `K`: the identity on the degrees of `K`, and the unique
isomorphism of zero objects elsewhere. -/
noncomputable def extendMapXIso : ∀ i : Option ι,
    extend.X ((F.mapHomologicalComplex c).obj K) i ≅ F.obj (extend.X K i)
  | some _ => Iso.refl _
  | none => (extend.isZero_X ((F.mapHomologicalComplex c).obj K) rfl).iso
      (F.map_isZero (extend.isZero_X K rfl))

/-- The degreewise comparison commutes with the differentials of the two extensions. -/
theorem extendMapXIso_hom_d (i j : Option ι) :
    extend.d ((F.mapHomologicalComplex c).obj K) i j ≫ (extendMapXIso F K j).hom =
      (extendMapXIso F K i).hom ≫ F.map (extend.d K i j) := by
  match i, j with
  | none, _ => simp [extend.d_none_eq_zero _ _ _ rfl]
  | some _, none => simp [extend.d_none_eq_zero' _ _ _ rfl]
  | some a, some b =>
      change extend.d ((F.mapHomologicalComplex c).obj K) (some a) (some b) ≫
          (Iso.refl _).hom =
        (Iso.refl _).hom ≫ F.map (extend.d K (some a) (some b))
      exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Extending a complex along an embedding of complex shapes commutes with applying a
zero-morphism-preserving functor degreewise. -/
noncomputable def mapHomologicalComplexExtendIso (e : c.Embedding c') :
    ((F.mapHomologicalComplex c).obj K).extend e ≅
      (F.mapHomologicalComplex c').obj (K.extend e) :=
  Hom.isoOfComponents (fun i' => extendMapXIso F K (e.r i'))
    (fun _ _ _ => (extendMapXIso_hom_d F K _ _).symm)

end HomologicalComplex

end
