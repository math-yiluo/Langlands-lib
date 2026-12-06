module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.RingHom.Flat
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.Locality
public import StacksFrontier.Algebra.Homology.KFlat
public import StacksFrontier.Homology.ExtendScalars.Flat
public import StacksFrontier.RingTheory.Tor.TorOneBaseChange
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# K-injective complexes under change of rings

Let `f : R → S` be a ring map. This file collects the three ways K-injectivity of a cochain
complex of modules travels along `f`:

* along restriction of scalars `(-)_R : Mod_S → Mod_R`, when `f` is flat;
* back along restriction of scalars, when `f` is an epimorphism of rings;
* along coextension of scalars `Hom_R(S, -) : Mod_R → Mod_S`, for any `f`.

All three are instances of one criterion, Stacks Tag 08BJ: a functor with a left adjoint that
preserves acyclicity carries K-injective complexes to K-injective complexes — except for the
epimorphism case, where instead restriction of scalars is *full*, so a null-homotopy downstairs
is the image of one upstairs.

## Background

For a ring `R`, `Mod_R` is the abelian category of left `R`-modules (`ModuleCat R`) and `K(𝒜)`
is the homotopy category of cochain complexes in `𝒜`. A cochain complex is *acyclic* if all its
cohomology objects vanish (`HomologicalComplex.Acyclic`), and *K-injective* (Stacks Tag 070H)
if `Hom_{K(𝒜)}(M, I) = 0` for every acyclic `M` — equivalently, every chain map from an acyclic
complex to it is null-homotopic, which is `CochainComplex.IsKInjective`.

Restriction of scalars `ModuleCat.restrictScalars f` regards an `S`-module as an `R`-module via
`r • n := f r • n`; coextension of scalars `ModuleCat.coextendScalars f` sends an `R`-module `M`
to the `R`-linear maps `S → M` with `(b · φ) b' := φ (b' b)`. Both act degreewise on complexes
via `Functor.mapHomologicalComplex`. Complexes are cochain complexes indexed by `ℤ`, with no
boundedness hypotheses.

## Main definitions

* `coextendComplex`: coextension of scalars applied degreewise to cochain complexes.

## Main results

* `isKInjective_restrictScalars_of_flat`: restriction of scalars along a flat ring map preserves
  K-injectivity.
* `isKInjective_of_restrictScalars_of_isEpi`: for an epimorphism of rings, a complex of
  `S`-modules that is K-injective over `R` is K-injective over `S`.
* `coextend_isKInjective`: coextension of scalars preserves K-injectivity.

## Universes

Module universes are forced to dominate the universe of the *target* ring, because the
adjunctions driving the proofs only exist there. `ModuleCat.restrictCoextendScalarsAdj.{v, u₁, u₂}`
is an adjunction `restrictScalars.{max v u₂, u₁, u₂} f ⊣ coextendScalars.{u₁, u₂, max v u₂} f`,
and this already shows in the functor itself, since `S →ₗ[R] M` lands in `Type (max u₂ w)`.
Stating the modules at a free universe `v` would demand `v = max v u₂`, which is not a solvable
level constraint; setting `u₂ := 0` recovers the `{S : Type}` form, where `max v 0 = v` made the
module universe look free.

Two rings in independent universes `u₁`, `u₂` are fine for the epimorphism and coextension
results. The flat case is stated with `R` and `S` in a single universe because its engine,
`acyclic_extendScalarsComplex_of_flat`, is.

## References

* [Stacks Project, Tag 0915](https://stacks.math.columbia.edu/tag/0915)
* [Stacks Project, Tag 0916](https://stacks.math.columbia.edu/tag/0916)
* [Stacks Project, Tag 0917](https://stacks.math.columbia.edu/tag/0917)
-/

@[expose] public section

open CategoryTheory

universe u₁ u₂ v w

/-! ### Restriction of scalars along a flat ring map -/

section Flat
set_option backward.isDefEq.respectTransparency false

end Flat

/-! ### Restriction of scalars along an epimorphism of rings -/

section Epi

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S]

end Epi

/-! ### Coextension of scalars -/

section Coextend

/-- The coextension-of-scalars functor `Hom_R(S, -)` is additive: as a right adjoint it
preserves limits, hence finite products. -/
instance coextendScalars_additive {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S) :
    (ModuleCat.coextendScalars.{u₁, u₂, max v u₂} f).Additive := by
  have : Limits.PreservesLimits (ModuleCat.coextendScalars.{u₁, u₂, max v u₂} f) :=
    (ModuleCat.restrictCoextendScalarsAdj.{v, u₁, u₂} f).rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- Coextension of scalars `Hom_R(S, -)` along a ring map `f : R → S`, applied degreewise to
cochain complexes of `R`-modules to produce cochain complexes of `S`-modules. -/
noncomputable def coextendComplex {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S) :
    CochainComplex (ModuleCat.{max v u₂} R) ℤ ⥤ CochainComplex (ModuleCat.{max v u₂} S) ℤ :=
  (ModuleCat.coextendScalars.{u₁, u₂, max v u₂} f).mapHomologicalComplex _

end Coextend

end
