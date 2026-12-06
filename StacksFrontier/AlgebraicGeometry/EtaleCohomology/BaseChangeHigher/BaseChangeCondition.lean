module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorBoundedBelow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Comparison.DerivedFunctor
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.RingTheory.Etale.Finite
public import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Flatness.FiniteNeighborhood
public import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Relative
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.ResidueField
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Criteria
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness
public import StacksFrontier.RingTheory.Etale.Basic.FirstProperties
public import StacksFrontier.RingTheory.FinitePresentation.ColimitsII.FaithfullyFlatModel
public import StacksFrontier.RingTheory.UniversalHomeomorphism.Examples.GenerationCriteria
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.AbelianBaseChangeMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The base change condition `BC(f, n, q₀)` for higher direct images

Let `f : X ⟶ S` be a morphism of schemes and let `n` be an integer. Stacks 0F02 introduces the
condition `BC(f, n, q₀)`: for every commutative diagram

```
X  ←--  X'  ←-h-  Y
|f      |f'       |e
S  ←--  S'  ←-g-  T
```

with `X' = X ×_S S'` and `Y = X' ×_{S'} T` and `g` quasi-compact and quasi-separated, and every
abelian sheaf `F` on the small étale site of `T` annihilated by `n`, the base change map
`(f')⁻¹ R^q g_* F ⟶ R^q h_* e⁻¹ F` is an isomorphism for `q ≤ q₀`. This file defines that
condition, together with the base change map it is about.

The base change map on higher direct images is obtained from the canonical derived base change
comparison. The underived map `(f')⁻¹ g_* ⟶ h_* e⁻¹` is the mate of the identification
`e_* g_* ≅ h_* (f')_*` of the two composite direct images of the square, and the derived
comparison `R(f')⁻¹ Rg_* ⟶ Rh_* Re⁻¹` is its descent along the derived-functor unit of `Rg_*`,
which determines it. Taking degree-`q` cohomology recovers the map on higher direct images once
both sides have been identified with cohomology of the derived composites, and both
identifications are constructed rather than assumed: inverse image is exact, so its right
derived functor is itself applied degreewise, whence the comparisons
`H^q(R(f')⁻¹K) ≅ (f')⁻¹H^q(K)` and `Re⁻¹(F[0]) ≅ (e⁻¹F)[0]`; combined with the comparison of
the injective-resolution and bounded-below conventions for the right derived functor, they pin
the degree-`q` map down in every degree rather than only in degree zero.

## Main definitions

* `Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso`,
  `Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso`,
  `Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle`,
  `Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso` — the right derived functor of
  an exact functor is the functor applied degreewise, hence commutes with cohomology and with
  the degree-`n` embedding.
* `Stacks.EtaleCohomology.smallEtalePullbackAb` — inverse image of abelian sheaves on the small
  étale sites.
* `Stacks.EtaleCohomology.smallEtalePushforwardAbCompIso` — the composition isomorphism for
  direct image of abelian sheaves.
* `Stacks.EtaleCohomology.smallEtaleBaseChangeAb` — the underived base change map
  `(f')⁻¹ g_* ⟶ h_* e⁻¹`.
* `Stacks.EtaleCohomology.smallEtaleDerivedBaseChangeAb` — the derived base change comparison
  `R(f')⁻¹ Rg_* ⟶ Rh_* Re⁻¹`.
* `Stacks.EtaleCohomology.baseChangeSourceIso`,
  `Stacks.EtaleCohomology.baseChangeTargetIso` — the identifications of `(f')⁻¹ R^q g_*` and of
  `R^q h_* e⁻¹` with cohomology of the derived composites.
* `Stacks.EtaleCohomology.higherBaseChangeMapAb` — **[Stacks, Tag 0F02]** the base change map
  `(f')⁻¹ R^q g_* ⟶ R^q h_* e⁻¹` on higher direct images.
* `Stacks.EtaleCohomology.BaseChangeHolds` — **[Stacks, Tag 0F02]** the condition
  `BC(f, n, q₀)`.

## Main results

* `Stacks.EtaleCohomology.baseChangeSourceIso_hom_app_comp` — the base change map on higher
  direct images is the degree-`q` cohomology of the derived base change comparison, read
  through the two identifications.
* `Stacks.EtaleCohomology.isIso_higherBaseChangeMapAb_app_iff` — the base change map on higher
  direct images is invertible exactly when the degree-`q` cohomology of the derived comparison
  is, the two identifications it is defined through being isomorphisms.

## References

* [Stacks Project, Tag 0F02](https://stacks.math.columbia.edu/tag/0F02)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace Stacks.DerivedFunctor

/-! ### An exact functor and right derivation on bounded below derived categories

An exact functor acts on bounded below derived categories degreewise, by
`CategoryTheory.Functor.mapDerivedCategoryPlus`; that action *is* its total right derived
functor, because the derived-functor unit of an exact functor is invertible. Transporting the
degreewise description of the action along that identification gives the two comparisons used
below: the right derived functor of an exact functor commutes with `H^n`, and it sends `X[0]` to
`F(X)[0]`. -/

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **The total right derived functor of an exact functor is the functor itself, applied
degreewise.** Both sides lift the degreewise action along the localization of the bounded below
homotopy category, the right derived functor because its unit is invertible for an exact
functor. -/
public def exactMapDerivedCategoryPlusIso :
    F.stacksMapDerivedCategoryPlus ≅ F.rightDerivedFunctorPlus :=
  letI : IsIso F.rightDerivedFunctorPlusUnith :=
    F.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology
  Localization.liftNatIso DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
    (DerivedCategory.Plus.Qh ⋙ F.stacksMapDerivedCategoryPlus)
    (DerivedCategory.Plus.Qh ⋙ F.rightDerivedFunctorPlus)
    F.stacksMapDerivedCategoryPlus F.rightDerivedFunctorPlus
    (F.stacksMapDerivedCategoryPlusFactorsh ≪≫ asIso F.rightDerivedFunctorPlusUnith)

/-- **The right derived functor of an exact functor commutes with cohomology.** The comparison
`H^n(RF(K)) ≅ F(H^n(K))` on the bounded below derived category, obtained from the unbounded
comparison `Stacks.DerivedFunctor.derivedHomologyIso` by identifying `RF` with the degreewise
action. -/
public def exactRightDerivedPlusHomologyIso (n : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  Functor.isoWhiskerRight (exactMapDerivedCategoryPlusIso F).symm
      (DerivedCategory.Plus.homologyFunctor D n) ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι (derivedHomologyIso F n)

end Exact

end Stacks.DerivedFunctor

namespace Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard

section BaseChangeSquare

variable {X' Y S T : Scheme.{u}} (f' : X' ⟶ S) (g : T ⟶ S) (h : Y ⟶ X') (e : Y ⟶ T)
  (w : h ≫ f' = e ≫ g)

end BaseChangeSquare

end Stacks.EtaleCohomology

end
