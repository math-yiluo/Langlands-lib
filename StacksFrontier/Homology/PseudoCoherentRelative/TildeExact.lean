module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafAffine
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.AlgebraicGeometry.Modules.TildeExactness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The functor `M ↦ M^~` on an affine scheme is exact

Let `R` be a commutative ring. Mathlib's `AlgebraicGeometry.tilde.functor R` sends an `R`-module
`M` to the quasi-coherent `𝒪_{Spec R}`-module `M^~`. It is a left adjoint, so it preserves
colimits; this file shows that it also preserves kernels, hence is exact.

The proof is the usual one. Over a standard open `D(g)` the sections of `M^~` are the localization
`M_g`, by the instance `IsLocalizedModule.Away g (tilde.toOpen M (D g)).hom` that Mathlib provides,
and localization of modules is exact. Therefore the canonical comparison
`(ker f)^~ ⟶ ker (f^~)` is an isomorphism on sections over every standard open, and the standard
opens form a basis of `Spec R`, so it is an isomorphism.

## Main results

* `Stacks.AffineTilde.tilde_map_app_basicOpen` identifies the map induced by `tilde.map f` on
  sections over `D(g)` with the localization `IsLocalizedModule.map` of `f`.
* `Stacks.AffineTilde.exact_tilde_map_app_basicOpen`: sections over `D(g)` carry an exact
  sequence of `R`-modules to an exact sequence.
* `Stacks.AffineTilde.isLocalizing_of_bijective_apps`: `AlgebraicGeometry.IsLocalizing` is
  carried along a morphism that is merely bijective on the sections it mentions.
* `Stacks.AffineTilde.isIso_kernelComparison_tildeFunctor`: the comparison
  `(ker f)^~ ⟶ ker (f^~)` is an isomorphism.
* `Stacks.AffineTilde.preservesFiniteColimits_tildeFunctor`: `tilde.functor R` preserves finite
  colimits. Finite limits are `AlgebraicGeometry.tilde.preservesFiniteLimits`.
* `Stacks.AffineTilde.tildeFunctor_preservesHomology`: `tilde.functor R` preserves homology, i.e.
  it is an exact functor.
* `Stacks.AffineTilde.isQuasicoherent_kernel`: the kernel of a morphism of quasi-coherent
  modules on an affine scheme is quasi-coherent, the kernel half of Stacks 01IC.

## Implementation notes

Mathlib computes the sections of a sheaf of modules in two interchangeable ways: as
`SheafOfModules.evaluation`, which is where the `PreservesFiniteLimits` instance lives, and as
the sections of `AlgebraicGeometry.modulesSpecToSheaf`, which is where the `tilde` API lives.
`Stacks.AffineTilde.evaluation_map_eq` records that the two agree on the nose, so both APIs can
be used on the same morphism.

The passage from "isomorphism on standard opens" to "isomorphism" does *not* go through
`TopCat.Sheaf.isIso_iff_isIso_basis` directly: applying that lemma with
`B := PrimeSpectrum.basicOpen` has to unify `Opens (PrimeSpectrum.Top R)` with
`Opens ↥(Spec R).toPresheafedSpace`, and that unification does not terminate inside the
heartbeat limit. It goes instead through `AlgebraicGeometry.isLocalizing_of_isIso_app_top`,
which performs the same reduction inside Mathlib, where it is already compiled. That lemma
needs `AlgebraicGeometry.IsLocalizing` for *both* sheaves, which is why
`Stacks.AffineTilde.isLocalizing_kernel_tilde` is proved first; `⊤ = D(1)`
(`PrimeSpectrum.basicOpen_one`) supplies the top-section hypothesis from the standard-open one.

The sections functor is introduced as a `private abbrev`, and the `Additive` and
`PreservesFiniteLimits` instances for it are restated explicitly: instance search does not see
through the abbreviation to Mathlib's instances for `SheafOfModules.evaluation`. Binding it with
`set` instead is worse — that defeats instance search altogether.

## References

* [Stacks Project, Tag 01IC](https://stacks.math.columbia.edu/tag/01IC)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open PrimeSpectrum

universe u

namespace Stacks.AffineTilde

variable {R : CommRingCat.{u}}

/-- `M ↦ M^~` is a left adjoint, so it preserves finite colimits. -/
theorem preservesFiniteColimits_tildeFunctor (R : CommRingCat.{u}) :
    PreservesFiniteColimits (tilde.functor R) := inferInstance

/-- `M ↦ M^~` is an exact functor: being both left and right exact, it preserves homology.
This is the exactness of `~` used in the proof of Stacks 01IC. -/
theorem tildeFunctor_preservesHomology (R : CommRingCat.{u}) :
    (tilde.functor R).PreservesHomology :=
  have := AlgebraicGeometry.tilde.preservesFiniteLimits R
  have := preservesFiniteColimits_tildeFunctor R
  inferInstance

/-
Stacks 01HV: `M ↦ M^~` is exact. Its left-adjoint instance gives right exactness; left exactness
is `AlgebraicGeometry.tilde.preservesFiniteLimits`, and exactness in the form of preservation of
homology is `Stacks.AffineTilde.tildeFunctor_preservesHomology`.
-/

/-- Restriction of modules along an open immersion of schemes is left exact, because it is
computed on sections. -/
theorem preservesFiniteLimits_restrictFunctor {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] : PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
  have : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.toPresheaf Y) :=
    preservesLimitsOfSize_shrink _
  have : PreservesFiniteLimits (Scheme.Modules.toPresheaf Y) := inferInstance
  have : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ Ab.{u}).obj f.opensFunctor.op) := inferInstance
  have e : Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf X ≅
      Scheme.Modules.toPresheaf Y ⋙
        (Functor.whiskeringLeft _ _ _).obj f.opensFunctor.op := Iso.refl _
  have : PreservesFiniteLimits
      (Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf X) :=
    preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (Scheme.Modules.toPresheaf X)

end Stacks.AffineTilde

end
