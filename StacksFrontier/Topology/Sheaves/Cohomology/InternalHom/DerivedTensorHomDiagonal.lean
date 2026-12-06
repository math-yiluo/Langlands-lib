module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.TotalComplexNaturality
public import StacksFrontier.CategoryTheory.CommutingSquares
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Existence
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedSectionsOnDerivedObjects
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.TensorHomInterchange
public import StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.TotalComplexComparison
public import
StacksFrontier.Topology.Sheaves.Cohomology.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! # Moving a derived tensor factor inside a derived internal Hom

Let `(X, O_X)` be a ringed space and let `K`, `L`, `M` be objects of the derived category
`D(O_X)` of sheaves of `O_X`-modules. **Stacks 0BYS** asserts a canonical morphism

`K ⊗^L_{O_X} RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L_{O_X} L)`

in `D(O_X)`. This file constructs it, exactly as the source does.

Choose a K-flat complex `A` representing `K`, a K-injective complex `I` representing `L` and
any complex `N` representing `M`. Then `SheafHom(N, I)` represents `RSheafHom(M, L)`, because a
K-injective target computes the derived internal Hom (Stacks 0A97); a K-flat left factor
computes the derived tensor product (Stacks 06YU), so the source of the morphism is the class
of `Tot(A ⊗_{O_X} SheafHom(N, I))` and `K ⊗^L_{O_X} L` is the class of `Tot(A ⊗_{O_X} I)`.
Choosing a quasi-isomorphism `q : Tot(A ⊗_{O_X} I) ⟶ J` with `J` K-injective, the target is the
class of `SheafHom(N, J)`, and the morphism is the class of the composite

`Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I)) ⟶ SheafHom(N, J)`

whose first map is the canonical complex-level morphism of Stacks 0BYR (equivalently, of its
ringed-site form Stacks 0BYT) and whose second is induced by `q`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedTensorHomModelMap`: the complex-level composite above,
  between the chosen representatives.
* `AlgebraicGeometry.RingedSite.derivedTensorHomSourceIso` and
  `AlgebraicGeometry.RingedSite.derivedTensorHomTargetIso`: the comparisons identifying the
  source and the target of the morphism with classes of complexes.
* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal`: the canonical morphism, on a ringed
  site.
* `Stacks.SheafOfModules.DerivedTensorHomDiagonal`: on a ringed space, the datum of such a
  morphism for every triple of objects of `D(O_X)`, together with the characterisation that
  pins it down on the chosen representatives and its functoriality in all three objects.
* `Stacks.SheafOfModules.canonicalDerivedTensorHomDiagonal`: **Stacks 0BYS**, the canonical
  such datum.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_eq`: the morphism is the class of the
  complex-level morphism, conjugated by the two comparisons. This is what makes the datum
  content rather than an arbitrary morphism, and
  `AlgebraicGeometry.RingedSite.eq_derivedTensorHomDiagonal` is the resulting uniqueness.
* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_natural_left`,
  `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_natural_hom` and
  `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_natural_right`: **Stacks 0BYS**, the
  morphism is covariant in the tensor factor `K`, covariant in the target `L` of the internal
  Hom and contravariant in its source `M`, for arbitrary morphisms of `D(O)`.
* `Stacks.SheafOfModules.DerivedTensorHomDiagonal.map_unique`: the characterisation determines
  the morphism, so any two such data agree.
* `Stacks.SheafOfModules.exists_derivedTensorHomDiagonal`: the datum exists.

## What this file does not contain

The characterisation `derivedTensorHomDiagonal_eq` is stated at the *chosen* representatives —
`kFlatModel` for `K`, `kInjectiveModel` for `L` and for `M`, and the functorial K-injective
resolution of `Tot(A ⊗ I)` for `J` — and not at an arbitrary K-flat `A`, K-injective `I`,
arbitrary `N`, K-injective `J` and quasi-isomorphism `q : Tot(A ⊗ I) ⟶ J`. It is still what
determines the morphism, by `DerivedTensorHomDiagonal.map_unique`, but it is weaker than the
form in which the source states its construction. Generalising it is now a matter of
transporting the construction along the comparisons once more: for `I`, `N`, `J` and `q` the
lift exists because the chosen models there are K-injective, and for `A` the roof argument used
for the functoriality in the tensor factor applies verbatim. Both are duplications of work
already done here rather than new input, and neither is carried out.

## Implementation notes

Everything is carried out on the ringed site of the opens of the space, along
`Stacks.SheafOfModules.ringedSite`, because that is where all the inputs live in one
vocabulary: the derived internal Hom bifunctor and its K-injective model comparisons
(`AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor`,
`derivedSheafHomResolutionComparison`, `derivedSheafHomComparison`), the derived tensor product
with its one-sided K-flat comparison
(`Stacks.SheafOfModules.canonicalDerivedTensorProduct`), and the complex-level morphism. For
that complex-level morphism the ringed-site form `tensorHomInterchange` of Stacks 0BYT is used
rather than the ringed-space form `Stacks.SheafOfModules.diagonalBetter` of Stacks 0BYR: the
two are the same morphism, both being characterised by `k ⊗ φ ↦ (m ↦ k ⊗ φ(m))` on homogeneous
local pure tensors, but they are stated against the two parallel spellings of the induced map
of internal Hom complexes — `AlgebraicGeometry.RingedSite.homMap` and
`Stacks.Cohomology.InternalHom.sheafHomComplexMap` — and only the first is the spelling in
which the comparisons of the derived internal Hom are stated. Identifying the two spellings is
not done here.

There are likewise two total tensor-product complexes on a ringed site, and both occur. The
complex-level morphism is stated at `AlgebraicGeometry.RingedSite.tensorTotal`, which
sheafifies the total complex of the presheaf tensor double complex, while the K-flat
comparisons of the derived tensor product are stated at
`Stacks.SheafOfModules.Tensor.tensorComplex`, which totalises the sheaf tensor double complex.
The bridge is `AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex`, and it appears once
in each of the two comparison isomorphisms.

The functoriality in the tensor factor is the one clause that does not follow from lifting the
given morphism of `D(O)` to the chosen representatives: those are K-flat and not K-injective,
so `AlgebraicGeometry.RingedSite.exists_Q_map_eq_of_isKInjective` does not apply, as it does
for the other two variables. It is obtained instead from a roof with a **K-flat apex**: a
morphism `Q A ⟶ Q A'` is a right fraction `inv (Q s₀) ≫ Q g₀` by `DerivedCategory.right_fac`,
and replacing the apex of that fraction by a K-flat resolution of it (Stacks 06YS,
`Stacks.SheafOfModules.exists_kFlat_quasiIso`) gives `A ⟵ P ⟶ A'` with all three complexes
K-flat and the left leg invertible in `D(O)`. The one-sided K-flat comparison of Stacks 06YU is
then available at all three vertices, and `isIso_of_square` turns that into invertibility of
`Q(Tot(s ⊗ 1_Z))` for an **arbitrary** second factor `Z` — which is what the internal Hom
complex `SheafHom(N, I)` and the complex `I` occurring here need, neither being K-flat. No
acyclicity or mapping-cone argument is involved: the mapping cone of the right leg of the
obvious roof `A ⟶ kInjectiveModel K' ⟵ A'` is *not* K-flat, since `kInjectiveModel K'` is not,
so that roof does not work and the K-flat apex is what makes the argument go through.

The chosen representatives are `AlgebraicGeometry.RingedSite.kFlatModel` for `K`,
`AlgebraicGeometry.RingedSite.kInjectiveModel` for `L` and for `M`, and the functorial
K-injective resolution `AlgebraicGeometry.RingedSite.kInjectiveResolution` of `Tot(A ⊗ I)` for
`J`, with `q` its augmentation. No condition is placed on the representative of `M`: the
derived internal Hom out of an arbitrary source is computed by a K-injective target, and the
K-injective model is used there only as *some* complex representing the object.

The comparison isomorphisms are composites of three and of four factors, and each functoriality
proof is assembled from one commuting square per factor by the two private gluing lemmas
`CategoryTheory.square_comp` and `CategoryTheory.square_comp'`, which differ only in how the
right-hand side is bracketed; this keeps every step a single `rw` against a term whose size would
otherwise make associativity normalisation the dominant cost. The last square of the tensor side is
closed in term mode rather than by `rw`, because `HomologicalComplex.mapBifunctorMap` and
`Stacks.SheafOfModules.Tensor.tensorComplex` are two spellings of one object that `rw` cannot
reconcile while Mathlib's `getColimitCocone` stays unexposed — the hazard already recorded in the
implementation notes of
`StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.OnARingedSite`.

The universes are the diagonal `RingedSite.{u, u, u}` of the whole derived internal Hom
cluster, which is where `derivedSheafHomBifunctor` is stated; see the implementation notes of
`StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedInternalHom`.

## References

* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 0BYT](https://stacks.math.columbia.edu/tag/0BYT)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})

section SourceLift

variable {M M' : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))}
  {h : M' ⟶ M} {t : kInjectiveModel X M' ⟶ kInjectiveModel X M}
  (ht : DerivedCategory.Q.map t =
    (kInjectiveModelIso X M').hom ≫ h ≫ (kInjectiveModelIso X M).inv)

end SourceLift

variable [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u,
    u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Stacks.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

section Construction

variable (K L M : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)))

/-- The chosen complex model of `K ⊗^L_O L`: the total tensor product of the chosen K-flat
representative of `K` with the chosen K-injective representative of `L`. -/
abbrev derivedTensorHomTensorModel :
    CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  tensorTotal X (kFlatModel X K) (kInjectiveModel X L)

/-- The chosen complex model of `K ⊗^L_O RSheafHom(M, L)`: the total tensor product of the
chosen K-flat representative of `K` with the internal Hom complex from the chosen
representative of `M` into the chosen K-injective representative of `L`. -/
abbrev derivedTensorHomSourceModel :
    CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  tensorTotal X (kFlatModel X K)
    (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj

/-- The chosen complex model of `RSheafHom(M, K ⊗^L_O L)`: the internal Hom complex from the
chosen representative of `M` into the chosen K-injective resolution of the complex model of
`K ⊗^L_O L`. -/
abbrev derivedTensorHomTargetModel :
    CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  (sheafHomComplex X (kInjectiveModel X M)
    ((kInjectiveResolution X).obj (derivedTensorHomTensorModel X K L))).obj

/-- The complex-level morphism of Stacks 0BYR between the chosen representatives, followed by
the map induced by the K-injective resolution of the total tensor product. -/
def derivedTensorHomModelMap :
    derivedTensorHomSourceModel X K L M ⟶ derivedTensorHomTargetModel X K L M :=
  tensorHomInterchange X (kFlatModel X K) (kInjectiveModel X L) (kInjectiveModel X M) ≫
    homMap X (𝟙 (kInjectiveModel X M))
      ((kInjectiveAugmentation X).app (derivedTensorHomTensorModel X K L))

/-- `RSheafHom(M, L)` is the class of the internal Hom complex from the chosen representative
of `M` into the chosen K-injective representative of `L`. -/
def derivedSheafHomObjectsKInjectiveModelIso :
    ((derivedSheafHomBifunctor X).obj (op M)).obj L ≅
      DerivedCategory.Q.obj
        (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj :=
  derivedSheafHomObjectsModelIso X (kInjectiveModelIso X M) (kInjectiveModelIso X L) ≪≫
    derivedSheafHomComparison X (kInjectiveModel X M) (kInjectiveModel X L)

/-- `K ⊗^L_O L` is the class of the total tensor product of the chosen K-flat representative
of `K` with the chosen K-injective representative of `L`, by the one-sided K-flat comparison
of Stacks 06YU and the comparison of the two total tensor-product complexes. -/
def derivedTensorObjectsKFlatLeftModelIso :
    ((Stacks.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L ≅
      DerivedCategory.Q.obj (derivedTensorHomTensorModel X K L) :=
  ((Stacks.SheafOfModules.derivedTensorProductFunctor X).mapIso
      (kFlatModelIso X K).symm).app L ≪≫
    ((Stacks.SheafOfModules.derivedTensorProductFunctor X).obj
        (DerivedCategory.Q.obj (kFlatModel X K))).mapIso (kInjectiveModelIso X L).symm ≪≫
      (Stacks.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft
          (kFlatModel X K) (kInjectiveModel X L) (isKFlat_kFlatModel X K) ≪≫
        (DerivedCategory.Q.mapIso (tensorTotalIsoTensorComplex X (kFlatModel X K)
          (kInjectiveModel X L))).symm

/-- The source of the diagonal morphism is the class of its chosen complex model. -/
def derivedTensorHomSourceIso :
    ((Stacks.SheafOfModules.derivedTensorProductFunctor X).obj K).obj
        (((derivedSheafHomBifunctor X).obj (op M)).obj L) ≅
      DerivedCategory.Q.obj (derivedTensorHomSourceModel X K L M) :=
  ((Stacks.SheafOfModules.derivedTensorProductFunctor X).obj K).mapIso
      (derivedSheafHomObjectsKInjectiveModelIso X L M) ≪≫
    ((Stacks.SheafOfModules.derivedTensorProductFunctor X).mapIso
        (kFlatModelIso X K).symm).app
      (DerivedCategory.Q.obj
        (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj) ≪≫
      (Stacks.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft
          (kFlatModel X K)
          (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj
          (isKFlat_kFlatModel X K) ≪≫
        (DerivedCategory.Q.mapIso (tensorTotalIsoTensorComplex X (kFlatModel X K)
          (sheafHomComplex X (kInjectiveModel X M) (kInjectiveModel X L)).obj)).symm

/-- The target of the diagonal morphism is the class of its chosen complex model. -/
def derivedTensorHomTargetIso :
    ((derivedSheafHomBifunctor X).obj (op M)).obj
        (((Stacks.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) ≅
      DerivedCategory.Q.obj (derivedTensorHomTargetModel X K L M) :=
  ((derivedSheafHomBifunctor X).obj (op M)).mapIso
      (derivedTensorObjectsKFlatLeftModelIso X K L) ≪≫
    ((derivedSheafHomBifunctor X).mapIso (kInjectiveModelIso X M).op).app
        (DerivedCategory.Q.obj (derivedTensorHomTensorModel X K L)) ≪≫
      derivedSheafHomResolutionComparison X (kInjectiveModel X M)
        (derivedTensorHomTensorModel X K L)

/-- **The diagonal morphism of Stacks 0BYS.** For objects `K`, `L`, `M` of `D(O)` the canonical
morphism

`K ⊗^L_O RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L_O L)`

in `D(O)`: the class of the complex-level morphism of Stacks 0BYR between the chosen
representatives, conjugated by the comparisons identifying source and target with classes of
complexes. -/
def derivedTensorHomDiagonal :
    ((Stacks.SheafOfModules.derivedTensorProductFunctor X).obj K).obj
        (((derivedSheafHomBifunctor X).obj (op M)).obj L) ⟶
      ((derivedSheafHomBifunctor X).obj (op M)).obj
        (((Stacks.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) :=
  (derivedTensorHomSourceIso X K L M).hom ≫
    DerivedCategory.Q.map (derivedTensorHomModelMap X K L M) ≫
      (derivedTensorHomTargetIso X K L M).inv

/-- **The diagonal morphism is the complex-level morphism of Stacks 0BYR**, read through the
two comparisons. In particular it is not an arbitrary morphism between the two objects. -/
theorem derivedTensorHomDiagonal_eq :
    (derivedTensorHomSourceIso X K L M).inv ≫ derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIso X K L M).hom =
      DerivedCategory.Q.map (derivedTensorHomModelMap X K L M) := by
  rw [derivedTensorHomDiagonal]
  simp

end Construction

section Naturality

variable (K L : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)))
  {M M' : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))}
  {h : M' ⟶ M} {t : kInjectiveModel X M' ⟶ kInjectiveModel X M}
  (ht : DerivedCategory.Q.map t =
    (kInjectiveModelIso X M').hom ≫ h ≫ (kInjectiveModelIso X M).inv)

section TargetVariable

variable (K : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)))
  {L L' : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))}
  (M : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)))
  {v : L ⟶ L'} {s : kInjectiveModel X L ⟶ kInjectiveModel X L'}
  (hs : DerivedCategory.Q.map s =
    (kInjectiveModelIso X L).hom ≫ v ≫ (kInjectiveModelIso X L').inv)

end TargetVariable

section TensorVariable

variable (L M : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)))

variable {K K' : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))}
  {w : K ⟶ K'}

section Roof

variable {P : CochainComplex (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
  (hP : Stacks.SheafOfModules.IsKFlat X.O P)
  {sr : P ⟶ kFlatModel X K} {gr : P ⟶ kFlatModel X K'}
  (hsr : IsIso (DerivedCategory.Q.map sr))
  (hfac : DerivedCategory.Q.map sr ≫ (kFlatModelIso X K).hom ≫ w ≫
    (kFlatModelIso X K').inv = DerivedCategory.Q.map gr)

end Roof

end TensorVariable

end Naturality

end AlgebraicGeometry.RingedSite

namespace Stacks.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ A, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

namespace DerivedTensorHomDiagonal

variable {Rc}

end DerivedTensorHomDiagonal

end Stacks.SheafOfModules

end
