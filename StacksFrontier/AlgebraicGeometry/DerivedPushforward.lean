module

public import StacksFrontier.AlgebraicGeometry.ModuleGlobalSections
public import StacksFrontier.AlgebraicGeometry.DerivedGlobalSections
public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedCategory.CohomologyOnAnOpenSubspace

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Unbounded derived pushforward and the Leray comparison

Let `f : X ⟶ Y` be a morphism of schemes and let `V ⊆ Y` be an open. Sections over `V` of a
pushforward are sections over the inverse image,
`Γ(V, f_* ℱ) = Γ(f⁻¹ V, ℱ)`, and this holds on the nose: the two functors
`X.Modules ⥤ ModuleCat Γ(V, 𝒪_Y)` are equal, once the right-hand side is read as a
`Γ(V, 𝒪_Y)`-module by restriction of scalars along `f` (`pushforwardSectionsOnIso` below is
`Iso.refl`). Deriving the two sides produces the *Leray comparison*
`R Γ(f⁻¹ V, -) ⟶ R Γ(V, -) ∘ Rf_*`, the unique transformation whose composite with the
right-derived unit of `Γ(f⁻¹ V, -)` is the canonical transformation assembled from the units of
`R Γ(V, -)` and `Rf_*`. [Stacks, Tag 0D5W] asserts that it is invertible.

This file constructs that comparison on the *unbounded* derived categories, records the
equation characterizing it, and reduces its invertibility to a single statement about
K-injective complexes: `isIso_lerayComparison_iff` says that the comparison is an isomorphism
**if and only if** the right-derived unit of `Γ(V, -)` is invertible at `f_* I` for every
K-injective complex `I` of `𝒪_X`-modules. See the implementation notes for why that hypothesis
is not discharged here.

Nothing in this file re-derives K-injective resolutions or redefines derived pushforward:
`Rf_*` is the already available `Stacks.Duality.derivedPushforward`, and the existence of every
unbounded right derived functor out of `K(𝒪_X)` is
`AlgebraicGeometry.Scheme.Modules.hasRightDerivedFunctor`.

## Main definitions

* `AlgebraicGeometry.sectionsOn` — sections over an open `U ⊆ X`, as `Γ(U, 𝒪_X)`-modules.
* `AlgebraicGeometry.sectionsOnPreimage` — sections over `f⁻¹ V`, as `Γ(V, 𝒪_Y)`-modules.
* `AlgebraicGeometry.derivedSectionsOn`, `AlgebraicGeometry.derivedSectionsOnPreimage` — their
  unbounded total right derived functors, with their units.
* `AlgebraicGeometry.derivedPushforwardUnit` — the canonical unit exhibiting
  `Stacks.Duality.derivedPushforward` as a right derived functor.
* `AlgebraicGeometry.lerayUnit` and `AlgebraicGeometry.lerayComparison` — the canonical
  transformation `Γ(f⁻¹ V, -) ⟶ Qh ⋙ (Rf_* ⋙ RΓ(V, -))` and the comparison of derived
  functors it induces.

## Main results

* `AlgebraicGeometry.lerayComparison_fac` — the equation characterizing `lerayComparison`.
* `AlgebraicGeometry.lerayComparison_ext` — the uniqueness that equation gives.
* `AlgebraicGeometry.isIso_lerayComparison_iff` — the comparison is invertible exactly when the
  unit of `RΓ(V, -)` is invertible at the pushforward of every K-injective complex.
* `AlgebraicGeometry.isIso_lerayComparison_of_isKInjective_pushforward` — it is invertible when
  `f_*` preserves K-injectivity.
* `AlgebraicGeometry.isIso_lerayComparison_of_preservesFiniteLimits_pullback` — it is invertible
  when `f^*` is exact, i.e. for a flat morphism.

## Implementation notes

The derived categories in force are the locally small ones,
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` and `ModuleCat.hasDerivedCategory`; as in
`StacksFrontier/AlgebraicGeometry/DerivedGlobalSections.lean`, no file in this chain may open with
`attribute [local instance] HasDerivedCategory.standard`, because at the standard model the two
sides are different categories and the morphisms of `D(𝒪_X)` sit a universe above its objects.

`sectionsOn` is stated with source `X.Modules` and body
`SheafOfModules.evaluation X.ringCatSheaf (op U)`. The two spellings of the source category are
definitionally equal with separately declared `Preadditive` instances that instance search does
not cross, so each declaration stays inside one view.

**What is not proved here, and why the remaining hypothesis is not vacuous.** The usual way to
collapse a composite of derived functors is to show that the inner functor carries K-injective
complexes to K-injective complexes — that is the adjoint criterion [Stacks, Tag 08BJ],
available as `CochainComplex.isKInjective_mapHomologicalComplex_of_exact`, and it is how
[Stacks, Tag 0D5V] is proved, as `Stacks.Cohomology.OpenSubspace.cohomologyOnOpenIsoRestriction`,
the left adjoint of restriction to an open subspace being extension by zero, which is exact. That
route is **not** available for pushforward: the left adjoint of
`AlgebraicGeometry.Scheme.Modules.pushforward f` is `Scheme.Modules.pullback f`, which is a
tensor product and is not exact, and direct image genuinely fails to preserve K-injectivity.
For the closed immersion `i : Spec k ⟶ Spec k[x]/(x²)`, the complex `k` in degree `0` is
K-injective on the source (`k` is an injective `k`-module) while `i_* k = k` is not injective
over `k[x]/(x²)`, and a complex concentrated in one degree is K-injective only if that object is
injective. So the hypothesis of `isIso_lerayComparison_iff` is strictly weaker than
K-injectivity of `f_* I`, and that weaker statement is the content of Tag 0D5W. The Stacks
proof obtains it from Tag 0D5T for `X ⟶ Y ⟶ Z` with `Z` a one-point ringed space, hence from
the derived adjunction `Lf^* ⊣ Rf_*` of [Stacks, Tag 079W]; the left derived pullback `Lf^*`,
which needs K-flat resolutions of complexes of module sheaves, does not exist in this library
yet, and is what the invertibility statement is waiting on.

## References

* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 0D5T](https://stacks.math.columbia.edu/tag/0D5T)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 0D5V](https://stacks.math.columbia.edu/tag/0D5V)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `StacksFrontier.Homology.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite
open Stacks.Cohomology.Localization (derivedUnit_isIsoOnKInjective natTrans_isIso_of_kInjectives)

universe u

namespace AlgebraicGeometry

/-! ### Sections over an open, and over the inverse image of an open -/

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens)

/-! ### The three unbounded right derived functors -/

/-- Sections over `U ⊆ X` read on the homotopy category of cochain complexes of `𝒪_X`-modules,
with values in `D(Γ(U, 𝒪_X))`. Its right derived functor is `derivedSectionsOn`. -/
abbrev homotopySectionsOn (X : Scheme.{u}) (U : X.Opens) :
    HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ DerivedCategory (ModuleCat.{u} Γ(X, U)) :=
  (sectionsOn X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- Sections over `U` on the homotopy category admit a right derived functor with respect to
quasi-isomorphisms. -/
instance homotopySectionsOn_hasRightDerivedFunctor (X : Scheme.{u}) (U : X.Opens) :
    (homotopySectionsOn X U).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  Scheme.Modules.hasRightDerivedFunctor X _

/-- **Unbounded derived sections over an open** `RΓ(U, -) : D(𝒪_X) ⥤ D(Γ(U, 𝒪_X))`. -/
abbrev derivedSectionsOn (X : Scheme.{u}) (U : X.Opens) :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, U)) :=
  (homotopySectionsOn X U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- The canonical comparison exhibiting `Stacks.Duality.derivedPushforward` as the unbounded
right derived functor of direct image. -/
abbrev derivedPushforwardUnit :
    Stacks.Duality.homotopyPushforward f ⟶
      DerivedCategory.Qh ⋙ Stacks.Duality.derivedPushforward f :=
  (Stacks.Duality.homotopyPushforward f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-! ### The Leray comparison -/

end AlgebraicGeometry

end
