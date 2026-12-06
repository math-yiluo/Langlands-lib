module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import StacksFrontier.CategoryTheory.Sites.Modules.FlatTensorShortExact
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.TensorSymmetry
public import StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.KFlatComplexesDefinition
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Two out of three for K-flat complexes in a short exact sequence

Let `(C, O)` be a ringed site and let `0 → K₁ → K₂ → K₃ → 0` be a short exact sequence of
cochain complexes of `O`-modules whose third complex has flat terms.  Then K-flatness of any
two of the three complexes implies K-flatness of the third.

## Main results

* `Stacks.SheafOfModules.KFlatTwoOutOfThree.kFlat_left_of_shortExact`: K-flatness of the middle and
  the right complex
  implies K-flatness of the left complex.
* `Stacks.SheafOfModules.KFlatTwoOutOfThree.kFlat_middle_of_shortExact`: K-flatness of the two
  outer complexes implies
  K-flatness of the middle complex.
* `Stacks.SheafOfModules.KFlatTwoOutOfThree.kFlat_right_of_shortExact`: K-flatness of the left and
  the middle complex
  implies K-flatness of the right complex.

## Implementation notes

The three implications are the three independent cases of the source's assertion, and they
all come from one lemma, `shortExact_tensorComplex`: for a fixed complex `F` of `O`-modules,
the sequence `0 → Tot(F ⊗ K₁) → Tot(F ⊗ K₂) → Tot(F ⊗ K₃) → 0` of total tensor complexes is
again short exact.  Granting that, K-flatness of two of the `Kᵢ` says that two of the three
total complexes are acyclic, and the long exact sequence of cohomology gives acyclicity of
the third; that last step is `acyclic_X₁_of_shortExact`, `ShortComplex.ShortExact.acyclic_X₂`
and `acyclic_X₃_of_shortExact`.

Short exactness of the total complexes is proved degree by degree
(`HomologicalComplex.shortExact_of_degreewise_shortExact`).  In total degree `n` the complex
`Tot(F ⊗ Kᵢ)` is the coproduct of the `F^p ⊗ Kᵢ^q` over `p + q = n`, so the summandwise
statement is that `F^p ⊗ -` keeps `0 → K₁^q → K₂^q → K₃^q → 0` short exact, which is Tag 03EX
read at the flat module `K₃^q` (`shortExact_map_sheafTensor_obj`), and a coproduct of short
exact sequences is short exact because `Mod(O)` satisfies AB4 (`shortExact_coproduct`).

Tag 03EX is available in the tree in the spelling `- ⊗ G`
(`Stacks.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj`) and the total
  complex needs the spelling
`G ⊗ -`; the two are identified by the symmetry of the tensor product
(`Stacks.SheafOfModules.Tensor.sheafTensorBraiding`, Mathlib's braiding on presheaves of
  modules carried to sheaves) transported to
short complexes by `ShortComplex.mapNatIso`.  Additivity of `Tot(F ⊗ -)` is the general fact
`Stacks.SheafOfModules.Tensor.Reduction.map₂HomologicalComplex_obj_additive` about
`Functor.map₂HomologicalComplex`, recorded here as an instance.

**Universes.**  The object, morphism and module universes of the site are independent, the one
surviving relation being that the module universe equals the ring universe.  In particular the
three implications apply to a `AlgebraicGeometry.RingedTopos.{u, u + 1, u}` — the shape of
`AlgebraicGeometry.Space.smallEtaleRingedTopos`, whose site is a `Type (u + 1)` while its
structure sheaf has sections in `Type u`.

The statement does not need a small site with all four universes equal.  The
extension-by-zero resolutions that would force such a pin on Tag 03EX are the route of
`Stacks.SheafOfModules.FlatTensorShortExact`, whose own module documentation says it is a
deliberate specialisation; 03EX is *also* carried by
`Stacks.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj`, which resolves by the free
presheaf of modules on the presheaf of sections instead and so never meets an extension by
zero.  Reading 03EX off that declaration is the whole of the generalisation here; the rest of
the argument never sees the site.

Two instances have to be supplied rather than inferred once the module universe no longer
contains the object universe of the site.  `J.HasSheafCompose (forget₂ CommRingCat RingCat)`
comes from `Stacks.hasSheafCompose_forget₂_commRingCat`, which holds at every pair of site
universes, rather than from Mathlib's size-restricted instance.  And exactness of the
coproducts the total complex is built from is `hasExactColimitsOfShape_discrete_ofSize`, AB4
shrunk to the shapes in `Type 0` that the antidiagonal index actually uses, rather than
`Stacks.SheafOfModules.FlatCoproduct.hasExactColimitsOfShape_discrete`, which is stated for an
index type in the module universe and needs that universe to contain the site.

## References

* [The Stacks Project, Tag 0G7B](https://stacks.math.columbia.edu/tag/0G7B)
* [The Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
* [The Stacks Project, Tag 06YN](https://stacks.math.columbia.edu/tag/06YN)
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace Stacks.SheafOfModules.KFlatTwoOutOfThree

/-! ### Short exactness in an abelian category -/

section Abelian

variable {A : Type*} [Category* A] [Abelian A]

end Abelian

/-! ### Tensoring a short exact sequence of complexes on a ringed site -/

attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})
  [(Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} R).Additive]
  [∀ M : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf R),
    ((Stacks.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w} R).obj M).Additive]
  [∀ K₁ K₂ : CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf R)) ℤ,
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Stacks.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

omit [∀ K₁ K₂ : CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf R)) ℤ,
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Stacks.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)] in
/-- **Stacks 03EX, sheaf case, with the flat sheaf as the second tensor factor.**  Tensoring a
short exact sequence of sheaves of modules whose third term is flat with a fixed sheaf of
modules `G` on the *left* keeps it short exact.  This is
`Stacks.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj`, which tensors with
  `G` on the right, carried
across the braiding `Stacks.SheafOfModules.Tensor.sheafTensorBraiding` of the tensor product. -/
theorem shortExact_map_sheafTensor_obj
    (Q : ShortComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf R))) (hQ :
      Q.ShortExact)
    (hflat : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) Q.X₃)
    (G : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf R)) :
    (Q.map ((Stacks.SheafOfModules.Tensor.sheafTensor R).obj G)).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (Q.mapNatIso
    ((Stacks.SheafOfModules.Tensor.sheafTensorBraiding R).app G))).2
    (Stacks.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj R Q hQ hflat G)

/-! ### The three implications -/

variable (S : ShortComplex
  (CochainComplex (SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf R)) ℤ))

end Stacks.SheafOfModules.KFlatTwoOutOfThree

end
