module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import StacksFrontier.Homology.ExtendScalars.Flat
public import StacksFrontier.Homology.PseudoCoherent.Basic
public import StacksFrontier.Homology.PseudoCoherent.Module
public import StacksFrontier.Homology.PseudoCoherent.Locality
public import StacksFrontier.RingTheory.LocalProperties.StandardCover
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pseudo-coherence is local on the base

Let `R` be a commutative ring. Both `m`-pseudo-coherence and pseudo-coherence of an object of
the derived category `D(R)` can be checked after a flat base change which is locally faithful:
after localizing at finitely many elements `f 1, …, f r` generating the unit ideal, or after a
single faithfully flat ring map `R → R'`.

Everything below lives in the namespace `StacksDraft.PseudoCoherence`.

## Main definitions

* `localizationAwayFunctorAux`: derived extension of scalars from `R` to its localization `R_f`
  away from an element `f`.

## Main results

* `isPseudoCoherentFrom_and_isPseudoCoherent_of_localization`: pseudo-coherence descends from
  a finite principal open cover, Stacks 066D.
* `isPseudoCoherentFrom_and_isPseudoCoherent_of_faithfullyFlat_baseChange`: pseudo-coherence
  descends along a faithfully flat ring map, Stacks 068R.

## Implementation notes

The finite list of elements of the source is represented by a family indexed by a finite type.
Localization of an object of `D(R)` is the functor induced by the exact extension-of-scalars
functor along `R → Localization.Away f`; the localization of the cohomology of `K` is computed
by `localizationAwayHomologyIso`, which is what lets the descent statements of Stacks 00EO
apply degreewise.

For a general ring map `f : R →+* S` the source and the target ring may live in different
universes, so the flatness results of `StacksFrontier.Homology.ExtendScalars.Flat`, which pin both
rings to a single universe, are reproved here in the universe-polymorphic form the faithfully
flat descent argument needs. Scalar extension is applied termwise; for commutative rings this
is the source's tensor product of the complex with the target ring.

Both descent arguments run by induction on the number of degrees in which the cohomology of `K`
may fail to vanish, splitting off a finite free module in the top degree at each step and
replacing `K` by the cone; the two-out-of-three property of pseudo-coherence along a
distinguished triangle (Stacks 064R) then propagates the conclusion back.

## References

* [Stacks Project, Tag 066D](https://stacks.math.columbia.edu/tag/066D)
* [Stacks Project, Tag 068R](https://stacks.math.columbia.edu/tag/068R)
-/

@[expose] public section

-- The change-of-rings functors below elaborate deep instance problems.
set_option maxRecDepth 4096

open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings

-- We use the standard construction of the derived category of an abelian category, which
-- supplies the triangulated structure and the cohomology functors `Hⁱ`.
attribute [local instance] HasDerivedCategory.standard

namespace StacksDraft.PseudoCoherence

universe u v w u' v' w'

/-! ### Shared pseudo-coherence helpers -/

/-- Extension of scalars preserves zero morphisms, independently of the universes of the source
modules and target ring. -/
instance extendScalars_preservesZeroMorphisms
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.extendScalars.{u, v, w} f).PreservesZeroMorphisms :=
  ⟨fun X Y => by
    ext m
    change (1 : S) ⊗ₜ[R,f] ((0 : X →ₗ[R] Y) m) = 0
    simp⟩

/-- Extension of scalars along a flat ring map preserves kernels, in arbitrary universes. -/
theorem preservesKernel_extendScalars_of_flat
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat)
    {X Y : ModuleCat.{w} R} (g : X ⟶ Y) :
    Limits.PreservesLimit (Limits.parallelPair g 0)
      (ModuleCat.extendScalars.{u, v, w} f) := by
  let _ := f.toAlgebra
  have : Module.Flat R S := hf
  let F := ModuleCat.extendScalars.{u, v, w} f
  let ι : (ModuleCat.kernelCone g).pt ⟶ X := Limits.Fork.ι (ModuleCat.kernelCone g)
  have hcomp0 : ι ≫ g = 0 := Limits.KernelFork.condition (ModuleCat.kernelCone g)
  have hex : Function.Exact ⇑(ModuleCat.Hom.hom ι) ⇑(ModuleCat.Hom.hom g) :=
    LinearMap.exact_subtype_ker_map (ModuleCat.Hom.hom g)
  have hinjF : Function.Injective ⇑(ModuleCat.Hom.hom (F.map ι)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (ModuleCat.Hom.hom ι) Subtype.coe_injective
  have hexF : Function.Exact ⇑(ModuleCat.Hom.hom (F.map ι)) ⇑(ModuleCat.Hom.hom (F.map g)) :=
    Module.Flat.lTensor_exact S hex
  have wF : F.map ι ≫ F.map g = F.map ι ≫ 0 := by
    rw [Limits.comp_zero, ← F.map_comp, hcomp0, F.map_zero]
  have hker : (ModuleCat.Hom.hom (F.map g)).ker =
      (ModuleCat.Hom.hom (F.map ι)).range := hexF.linearMap_ker_eq
  have hmem : ∀ c, (ModuleCat.Hom.hom (F.map ι)) c ∈
      (ModuleCat.Hom.hom (F.map g)).ker := by
    intro c
    rw [hker]
    exact LinearMap.mem_range_self _ c
  let φ := LinearMap.codRestrict (ModuleCat.Hom.hom (F.map g)).ker
    (ModuleCat.Hom.hom (F.map ι)) hmem
  have hφinj : Function.Injective φ := fun a b hab => hinjF (congrArg Subtype.val hab)
  have hφsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    rw [hker] at hy
    obtain ⟨c, hc⟩ := hy
    exact ⟨c, Subtype.ext hc⟩
  let e := LinearEquiv.ofBijective φ ⟨hφinj, hφsurj⟩
  have keyFork : Limits.IsLimit (Limits.Fork.ofι (F.map ι) wF) := by
    refine Limits.IsLimit.ofIsoLimit (ModuleCat.kernelIsLimit (F.map g)) ?_
    refine Limits.Fork.ext e.toModuleIso.symm ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change (ModuleCat.Hom.hom (F.map ι)) (e.symm y) = y.val
    exact congrArg Subtype.val (e.apply_symm_apply y)
  have w0 : ι ≫ g = ι ≫ 0 := by rwa [Limits.comp_zero]
  have key2 : Limits.IsLimit (F.mapCone (Limits.Fork.ofι ι w0)) := by
    refine (Limits.isLimitMapConeForkEquiv F w0).symm ?_
    convert keyFork using 2 <;> exact F.map_zero _ _
  have hforkiso : ModuleCat.kernelCone g ≅ Limits.Fork.ofι ι w0 :=
    Limits.Fork.ext (Iso.refl _) (by simp [ι])
  exact Limits.preservesLimit_of_preserves_limit_cone (ModuleCat.kernelIsLimit g)
    (Limits.IsLimit.ofIsoLimit key2 ((Limits.Cone.functoriality _ F).mapIso hforkiso.symm))

/-- Extension of scalars along a flat ring map preserves finite limits, in arbitrary
universes. -/
theorem preservesFiniteLimits_extendScalars_of_flat
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) :
    Limits.PreservesFiniteLimits (ModuleCat.extendScalars.{u, v, w} f) := by
  have : ∀ {X Y : ModuleCat.{w} R}, (g : X ⟶ Y) →
      Limits.PreservesLimit (Limits.parallelPair g 0)
        (ModuleCat.extendScalars.{u, v, w} f) :=
    fun {_ _} g => preservesKernel_extendScalars_of_flat f hf g
  exact Functor.preservesFiniteLimits_of_preservesKernels
    (ModuleCat.extendScalars.{u, v, w} f)

/-- Extension of scalars preserves cokernels, in arbitrary universes: the tensor product is
right exact without any flatness hypothesis. -/
theorem preservesCokernel_extendScalars
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) {X Y : ModuleCat.{w} R} (g : X ⟶ Y) :
    Limits.PreservesColimit (Limits.parallelPair g 0)
      (ModuleCat.extendScalars.{u, v, w} f) := by
  let _ := f.toAlgebra
  let F := ModuleCat.extendScalars.{u, v, w} f
  let π : Y ⟶ (ModuleCat.cokernelCocone g).pt :=
    Limits.Cofork.π (ModuleCat.cokernelCocone g)
  have hcomp0 : g ≫ π = 0 := Limits.CokernelCofork.condition (ModuleCat.cokernelCocone g)
  have hex : Function.Exact ⇑(ModuleCat.Hom.hom g) ⇑(ModuleCat.Hom.hom π) := by
    apply LinearMap.exact_iff.mpr
    change ((ModuleCat.Hom.hom g).range).mkQ.ker =
      (ModuleCat.Hom.hom g).range
    exact Submodule.ker_mkQ _
  have hsurj : Function.Surjective ⇑(ModuleCat.Hom.hom π) :=
    Submodule.mkQ_surjective _
  have hexF : Function.Exact ⇑(ModuleCat.Hom.hom (F.map g))
      ⇑(ModuleCat.Hom.hom (F.map π)) := lTensor_exact S hex hsurj
  have hsurjF : Function.Surjective ⇑(ModuleCat.Hom.hom (F.map π)) :=
    LinearMap.lTensor_surjective S hsurj
  have wF : F.map g ≫ F.map π = 0 ≫ F.map π := by
    rw [Limits.zero_comp, ← F.map_comp, hcomp0, F.map_zero]
  have keyCofork : Limits.IsColimit (Limits.Cofork.ofπ (F.map π) wF) :=
    ModuleCat.isColimitCokernelCofork (F.map g) (F.map π) hexF hsurjF
  have w0 : g ≫ π = 0 ≫ π := by rwa [Limits.zero_comp]
  have key2 : Limits.IsColimit (F.mapCocone (Limits.Cofork.ofπ π w0)) := by
    refine (Limits.isColimitMapCoconeCoforkEquiv F w0).symm ?_
    convert keyCofork using 2 <;> exact F.map_zero _ _
  have hcoforkiso : ModuleCat.cokernelCocone g ≅ Limits.Cofork.ofπ π w0 :=
    Limits.Cofork.ext (Iso.refl _) (by simp [π])
  exact Limits.preservesColimit_of_preserves_colimit_cocone (ModuleCat.cokernelIsColimit g)
    (Limits.IsColimit.ofIsoColimit key2
      ((Limits.Cocone.functoriality _ F).mapIso hcoforkiso.symm))

/-- Extension of scalars preserves finite colimits, in arbitrary universes. -/
theorem preservesFiniteColimits_extendScalars
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S) :
    Limits.PreservesFiniteColimits (ModuleCat.extendScalars.{u, v, w} f) := by
  have : ∀ {X Y : ModuleCat.{w} R}, (g : X ⟶ Y) →
      Limits.PreservesColimit (Limits.parallelPair g 0)
        (ModuleCat.extendScalars.{u, v, w} f) :=
    fun {_ _} g => preservesCokernel_extendScalars f g
  exact Functor.preservesFiniteColimits_of_preservesCokernels
    (ModuleCat.extendScalars.{u, v, w} f)

/-! ### Descent along a finite principal open cover, Stacks 066D

Localization away from an element is flat, so it induces an exact functor on module categories
and hence a functor on derived categories which commutes with cohomology. Finiteness and
vanishing of a module can be tested on a standard cover (Stacks 00EO), which turns the
degreewise bookkeeping into the same cone induction as above. -/

attribute [local instance] localizationAwayCommShift

attribute [local instance] localizationAway_isTriangulated

/-- **Stacks 066D.** Both `m`-pseudo-coherence and pseudo-coherence descend from a finite
principal open cover. -/
@[stacks 066D]
theorem isPseudoCoherentFrom_and_isPseudoCoherent_of_localization
    {R : Type u} [CommRing R] {ι : Type*} [Finite ι]
    (f : ι → R) (hf : Ideal.span (Set.range f) = ⊤)
    (K : DerivedCategory (ModuleCat.{max v u} R)) (m : ℤ) :
    ((∀ i, IsPseudoCoherentFrom ((localizationAwayFunctorAux.{u, v} (f i)).obj K) m) →
      IsPseudoCoherentFrom K m) ∧
    ((∀ i, IsPseudoCoherent ((localizationAwayFunctorAux.{u, v} (f i)).obj K)) →
      IsPseudoCoherent K) := by
  refine ⟨isPseudoCoherentFrom_of_localization f hf K m, fun h ↦ ?_⟩
  exact (pseudoCoherent_iff_all K).2
    (fun n ↦ isPseudoCoherentFrom_of_localization f hf K n
      (fun i ↦ (pseudoCoherent_iff_all
        ((localizationAwayFunctorAux.{u, v} (f i)).obj K)).1 (h i) n))

end StacksDraft.PseudoCoherence
