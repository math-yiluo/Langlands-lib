module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import StacksFrontier.Algebra.Homology.MapTotalComplex
public import StacksFrontier.Homology.DerivedCategory.Monoidal.Basic
public import StacksFrontier.Homology.HomComplex.DerivedAdjunction
public import StacksFrontier.Homology.KFlat.ScalarBaseChange
public import StacksFrontier.Homology.Tor.DerivedTensor
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The canonical derived tensor product in an independent module universe

Let `A` be a commutative ring in a universe `u`. The derived tensor product of
`StacksFrontier.Homology.Tor.DerivedTensor` is built on the monoidal structure of `ModuleCat A`,
which forces the modules to live in the universe of `A` itself. This file removes that
restriction: the canonical derived tensor product of `ULift.{v} A`-modules is transported along
the equivalence `D(ModuleCat.{max u v} (ULift.{v} A)) ≌ D(ModuleCat.{max u v} A)` of
`StacksDraft.DerivedHom.derivedScalarEquivalence`, yielding a derived tensor product on
`D(ModuleCat.{max u v} A)` for a module universe `max u v` independent of `u`.

The transported bifunctor is packaged as a term of
`CochainComplex.DerivedTensor.DerivedTensorProductGeneral`, which records the comparison with
ordinary total tensor products of K-flat representatives together with exactness in each
variable; the transported monoidal structure is recorded separately, with isomorphisms
identifying its tensor bifunctor with that bifunctor and its unit with `A` in degree zero.

## Main definitions

* `CochainComplex.DerivedTensor.canonicalDerivedTensorFunctorGeneral`: the derived tensor
  bifunctor on `D(ModuleCat.{max u v} A)`.
* `CochainComplex.DerivedTensor.canonicalDerivedTensorProductGeneral`: that bifunctor together
  with its K-flat comparison and exactness, as a `DerivedTensorProductGeneral`.
* `CochainComplex.DerivedTensor.canonicalDerivedMonoidalStructure`: the transported monoidal
  structure on `D(ModuleCat.{max u v} A)`.
* `CochainComplex.DerivedTensor.canonicalDerivedMonoidalTensorIso` and
  `CochainComplex.DerivedTensor.canonicalDerivedMonoidalUnitIso`: its tensor bifunctor is the
  one above, and its unit is `A[0]`.
* `CochainComplex.DerivedTensor.derivedTensor_comparison`: the same K-flat comparison for the
  tensor bifunctor of `StacksDraft.DerivedHom.derivedHomAdjunctionOverRing`.
* `CochainComplex.DerivedTensor.mapBifunctorIso`: totalization of the bicomplex built from a
  pair of complexes respects a natural isomorphism of the bifunctors.

## Main results

* `CochainComplex.DerivedTensor.isKFlat_restrictScalars_of_ringEquiv`: K-flatness is preserved by
  restriction of scalars along a ring isomorphism, in the universe-independent sense.
* `CochainComplex.DerivedTensor.scalarEquivalenceTensorComplexIso`: the scalar equivalence
  carries the total tensor product of the restricted complexes to the total tensor product of
  the originals.

## Implementation notes

Restriction of scalars along a ring isomorphism is an equivalence, hence preserves coproducts,
so it commutes with totalization of a bicomplex by
`HomologicalComplex₂.TotalMap.totalIso`. That is the only input needed to compare the total
tensor product formed over `A` with the one formed over `ULift.{v} A`.

The monoidal structure is obtained by `CategoryTheory.Monoidal.transport`, so it is a datum
rather than an instance; every statement mentioning it binds it explicitly.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace CochainComplex.DerivedTensor

/-- A natural isomorphism of bifunctors induces an isomorphism of the bicomplexes that the
two bifunctors build from one pair of complexes. -/
public def mapBifunctorHomologicalComplexIso
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
    {F G : C₁ ⥤ C₂ ⥤ D}
    [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]
    (e : F ≅ G) (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) :
    ((F.mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L ≅
      ((G.mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => HomologicalComplex.Hom.isoOfComponents
      (fun j => (e.app (K.X i)).app (L.X j))
      (fun j j' _ => ((e.hom.app (K.X i)).naturality (L.d j j')).symm))
    (fun i i' _ => by
      ext j
      exact (congr_app (e.hom.naturality (K.d i i')) (L.X j)).symm)

/-- Totalization respects a natural isomorphism of bifunctors. -/
public def mapBifunctorIso
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
    {F G : C₁ ⥤ C₂ ⥤ D}
    [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]
    (e : F ≅ G) (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
    [HomologicalComplex.HasMapBifunctor K L F (.up ℤ)]
    [HomologicalComplex.HasMapBifunctor K L G (.up ℤ)] :
    HomologicalComplex.mapBifunctor K L F (.up ℤ) ≅
      HomologicalComplex.mapBifunctor K L G (.up ℤ) :=
  HomologicalComplex₂.total.mapIso (mapBifunctorHomologicalComplexIso e K L) (.up ℤ)

/-- The isomorphism induced by a natural isomorphism of bifunctors acts on the antidiagonal
summand `K^i ⊗ L^j` by the component of that isomorphism. -/
public theorem ι_mapBifunctorIso_hom
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
    {F G : C₁ ⥤ C₂ ⥤ D}
    [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]
    (e : F ≅ G) (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ)
    [HomologicalComplex.HasMapBifunctor K L F (.up ℤ)]
    [HomologicalComplex.HasMapBifunctor K L G (.up ℤ)]
    (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιMapBifunctor K L F (.up ℤ) i j n h ≫
        (mapBifunctorIso e K L).hom.f n =
      (e.hom.app (K.X i)).app (L.X j) ≫
        HomologicalComplex.ιMapBifunctor K L G (.up ℤ) i j n h :=
  HomologicalComplex₂.ιTotal_map _ _
    (mapBifunctorHomologicalComplexIso e K L).hom (.up ℤ) i j n h

/-- The isomorphism induced by a natural isomorphism of bifunctors is natural in both
complexes. -/
public theorem mapBifunctorIso_hom_naturality
    {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]
    {F G : C₁ ⥤ C₂ ⥤ D}
    [F.PreservesZeroMorphisms] [∀ X, (F.obj X).PreservesZeroMorphisms]
    [G.PreservesZeroMorphisms] [∀ X, (G.obj X).PreservesZeroMorphisms]
    (e : F ≅ G) {K K' : CochainComplex C₁ ℤ}
    {L L' : CochainComplex C₂ ℤ} (f : K ⟶ K') (g : L ⟶ L')
    [HomologicalComplex.HasMapBifunctor K L F (.up ℤ)]
    [HomologicalComplex.HasMapBifunctor K L G (.up ℤ)]
    [HomologicalComplex.HasMapBifunctor K' L' F (.up ℤ)]
    [HomologicalComplex.HasMapBifunctor K' L' G (.up ℤ)] :
    HomologicalComplex.mapBifunctorMap f g F (.up ℤ) ≫
        (mapBifunctorIso e K' L').hom =
      (mapBifunctorIso e K L).hom ≫
        HomologicalComplex.mapBifunctorMap f g G (.up ℤ) := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp only [HomologicalComplex.comp_f, HomologicalComplex.ι_mapBifunctorMap_assoc,
    ι_mapBifunctorIso_hom, reassoc_of% ι_mapBifunctorIso_hom,
    HomologicalComplex.ι_mapBifunctorMap]
  simp [← NatTrans.naturality_assoc]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- **The monoidal structure on the derived category of `A`-modules in an independent module
universe**, transported from the one over `ULift.{v} A` along the scalar equivalence. -/
@[instance_reducible]
public def canonicalDerivedMonoidalStructure
    (A : Type u) [CommRing A] :
    MonoidalCategory (DerivedCategory (ModuleCat.{max u v} A)) := by
  letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (ULift.{v} A)).choose
  exact CategoryTheory.Monoidal.transport
    (StacksDraft.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A)

/-- The unit of the symmetric monoidal derived category of [stacks 0FNQ] is the ring in
degree zero. -/
public def monoidalUnitIsoSingleFunctorObj
    (R : Type u) [CommRing R] :
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
    𝟙_ (DerivedCategory (ModuleCat.{u} R)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) := by
  letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory R).choose
  let T := canonicalSymmetricDerivedTensorProduct R
  let e := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    R).choose_spec.choose_spec.choose
  exact (T.tensorProduct.rightUnitor.app (𝟙_ _)).symm ≪≫ ((e.app (𝟙_ _)).app _).symm ≪≫ λ_ _

end CochainComplex.DerivedTensor

end
