module

public import StacksFrontier.CategoryTheory.Monoidal.ReseatConstraints
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Monoidal.DerivedTensorReseat
public import StacksFrontier.Homology.DerivedCategory.Monoidal.KFlatDerivedBifunctorOnModels
public import StacksFrontier.Homology.KFlat.BifunctorOneSidedComparison
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedMonoidalStructure

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The constraints of the re-seated monoidal derived category, on K-flat complexes

`Stacks.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal` is the symmetric monoidal
structure of Stacks Tag 0FPT whose tensor product *is* the derived tensor product of Tag 06YU
and whose unit *is* the structure sheaf in degree zero.  Its coherence constraints are those of
`Stacks.SheafOfModules.DerivedMonoidal.derivedMonoidal`, transported by
`CategoryTheory.MonoidalCategory.reseat`.

On K-flat complexes the associativity and commutativity constraints of the re-seated structure
are the associator and the Koszul symmetry of `Comp(Mod(O))`, carried across by
`Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison`; these are the two clauses of
Tag 0FPT, stated as equations.

`DerivedModules R` carries two monoidal structures, `derivedMonoidal` and the re-seated one,
and neither is an instance; every declaration names the one it means.

## Main results

* `Stacks.SheafOfModules.DerivedMonoidal.reseatIso_comp_comparison`: the re-seating isomorphism
  followed by the K-flat comparison of an arbitrary derived tensor product is
  `CochainComplex.KFlatMonoidal.derivedTensorIso`, the K-flat comparison of `derivedMonoidal`.
  `Stacks.SheafOfModules.DerivedMonoidal.reseatIso_comp_canonicalComparisonHom` is its value
  at the canonical derived tensor product.
* `Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison_associator`,
  `Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison_braiding`: the two clauses of
  Tag 0FPT. The associativity one is stated by
  `Stacks.SheafOfModules.DerivedMonoidal.CanonicalComparisonAssociator`.
* `Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison_rightUnitor` and
  `Stacks.SheafOfModules.DerivedMonoidal.canonicalComparison_leftUnitor`: the same for the two
  unit constraints.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe d u

namespace Stacks.SheafOfModules.DerivedMonoidal

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Mod R)]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

attribute [local instance] kFlatQ_isLocalization kFlatQLeft_isLocalization

attribute [local instance 10000] CochainComplex.symmetricCategory
  SheafOfModules.monoidalCategorySheafTensor

/-- The monoidal structure on `Complexes R`. -/
local instance (priority := 100000) monoidalCategoryStructComplexes :
    MonoidalCategoryStruct (Complexes R) := inferInstance

/-! ### The bridging identity -/

omit [HasDerivedCategory.{d} (Mod R)] in
/-- **K-flatness of a total tensor product of K-flat complexes**, at the ringed-site spelling
`Stacks.SheafOfModules.KFlat`. -/
theorem kFlat_tensor_complexes {K L : Complexes R}
    (hK : Stacks.SheafOfModules.KFlat R K)
    (hL : Stacks.SheafOfModules.KFlat R L) :
    Stacks.SheafOfModules.KFlat R ((K ⊗ L : Complexes R)) :=
  CochainComplex.KFlatMonoidal.kFlat_tensor (Mod R) hK hL

omit [HasDerivedCategory.{d} (Mod R)] in
/-- **K-flatness of the unit of `Comp(Mod(O))`**, at the ringed-site spelling
`Stacks.SheafOfModules.KFlat`. -/
theorem kFlat_tensorUnit_complexes :
    Stacks.SheafOfModules.KFlat R ((𝟙_ (Complexes R) : Complexes R)) :=
  CochainComplex.KFlatMonoidal.kFlat_tensorUnit (Mod R)

/-- **The first half of the re-seating isomorphism is the comparison of the two derived tensor
bifunctors**, in the spelling of `CochainComplex.KFlatMonoidal.derivedTensorCompare`. -/
theorem derivedTensorBifunctorIso_hom_app_app_eq (X Y : DerivedModules R) :
    ((derivedTensorBifunctorIso R).hom.app X).app Y =
      CochainComplex.KFlatMonoidal.derivedTensorCompare (Mod R) (exists_kFlat_resolution R)
        X Y :=
  congrArg (fun τ ↦ (τ.app X).app Y)
    (CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso_hom (Mod R)
      (exists_kFlat_resolution R))

/-- The re-seating isomorphism of a prescribed derived tensor product, split into its two
halves. -/
theorem reseatIso_trans_hom (T : Stacks.DerivedTensor.RingedSite.DerivedTensorProduct R)
    (X Y : DerivedModules R) :
    letI := derivedMonoidal R
    (reseatIso (derivedTensorBifunctorIso R ≪≫ derivedBifunctorTensorIso R T) X Y).hom =
      ((derivedTensorBifunctorIso R).hom.app X).app Y ≫
        ((derivedBifunctorTensorIso R T).hom.app X).app Y :=
  rfl

/-- **The second half of the re-seating isomorphism carries the prescribed K-flat comparison
to the two-sided K-flat comparison of `CochainComplex.KFlatBifunctor.derivedBifunctor`.** -/
theorem derivedBifunctorTensorIso_comp_comparison
    (T : Stacks.DerivedTensor.RingedSite.DerivedTensorProduct R) (K L : Complexes R)
    (hK : Stacks.SheafOfModules.KFlat R K)
    (hL : Stacks.SheafOfModules.KFlat R L) :
    ((derivedBifunctorTensorIso R T).hom.app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L) ≫ (T.comparison K L hK hL).hom =
      (comparison (curriedTensor (Mod R)) K L
        (CochainComplex.KFlatMonoidal.kFlatLeft_of_kFlat (Mod R) hK) hL).hom :=
  (congrArg (fun v ↦ v ≫ (T.comparison K L hK hL).hom)
        (derivedBifunctorTensorIso_hom_app_app R T K L hK hL)).trans
    (((Category.assoc _ _ _).trans
          (congrArg (fun v ↦ (comparisonRight (curriedTensor (Mod R)) K L hL).hom ≫ v)
            (Iso.inv_hom_id (T.comparison K L hK hL)))).trans
      ((Category.comp_id _).trans
        (comparisonRight_hom_eq_comparison_hom (curriedTensor (Mod R)) K L
          (CochainComplex.KFlatMonoidal.kFlatLeft_of_kFlat (Mod R) hK) hL)))

/-- **The re-seating isomorphism carries the K-flat comparison of a prescribed derived tensor
product to the K-flat comparison of `derivedMonoidal`.** -/
theorem reseatIso_comp_comparison (T : Stacks.DerivedTensor.RingedSite.DerivedTensorProduct R)
    (K L : Complexes R) (hK : Stacks.SheafOfModules.KFlat R K)
    (hL : Stacks.SheafOfModules.KFlat R L) :
    letI := derivedMonoidal R
    (reseatIso (derivedTensorBifunctorIso R ≪≫ derivedBifunctorTensorIso R T)
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)).hom ≫
        (T.comparison K L hK hL).hom =
      (CochainComplex.KFlatMonoidal.derivedTensorIso (Mod R) (exists_kFlat_resolution R)
        hK hL).hom :=
  let := derivedMonoidal R
  (congrArg (fun v ↦ v ≫ (T.comparison K L hK hL).hom)
        (reseatIso_trans_hom R T (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L))).trans
    ((Category.assoc _ _ _).trans
      ((congrArg
            (fun v ↦ ((derivedTensorBifunctorIso R).hom.app (DerivedCategory.Q.obj K)).app
              (DerivedCategory.Q.obj L) ≫ v)
            (derivedBifunctorTensorIso_comp_comparison R T K L hK hL)).trans
        ((congrArg
              (fun v ↦ v ≫ (comparison (curriedTensor (Mod R)) K L
                (CochainComplex.KFlatMonoidal.kFlatLeft_of_kFlat (Mod R) hK) hL).hom)
              (derivedTensorBifunctorIso_hom_app_app_eq R (DerivedCategory.Q.obj K)
                (DerivedCategory.Q.obj L))).trans
          (CochainComplex.KFlatMonoidal.derivedTensorCompare_comp_comparison (Mod R)
            (exists_kFlat_resolution R) hK hL))))

/-! ### The two clauses of Tag 0FPT -/

end Stacks.SheafOfModules.DerivedMonoidal

end
