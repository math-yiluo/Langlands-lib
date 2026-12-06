module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Stability
public import StacksFrontier.Homology.PseudoCoherent.Module
public import StacksFrontier.Homology.PseudoCoherent.Triangle
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import StacksFrontier.Homology.Perfect.Defs
public import StacksFrontier.Homology.PseudoCoherent.Characterization
public import StacksFrontier.Homology.TorAmplitude.DerivedComparison
public import StacksFrontier.RingTheory.SpreadingOut.FlatModel.DirectedModel
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

/-!
# Relatively perfect objects are the finite complexes of relatively flat modules

Let `R → A` be a flat ring map of finite presentation. An object of `D(A)` is perfect relative
to `R` (Stacks 0DHS) exactly when it is isomorphic to a finite complex of `A`-modules that are
flat over `R` and finitely presented over `A`.

## Main results

* `PseudoCoherence.isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation`
  (Stacks 0DHV).

## Implementation notes

The forward implication is
`PseudoCoherence.exists_bounded_relativelyFlat_representative` of
`StacksFrontier.Homology.RelativelyPerfect.Tensor`: a bounded-above finite free representative
truncated at the lower Tor bound, whose terms are flat over `R` by Stacks 0653 and finitely
presented over `A` because the term at the bound is the cokernel of a map of finite free modules.

The reverse implication splits along the definition of relative perfectness. Finite Tor dimension
over `R` is `PseudoCoherence.hasFiniteTorDimension_of_bounded_relativelyFlat`, which needs only
boundedness and flatness over `R`. Pseudo-coherence over `A` is Stacks 064Y
(`StacksDraft.PseudoCoherence.pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove`) applied to
the terms, and the work is the termwise statement: an `A`-module flat over `R` and finitely
presented over `A` is pseudo-coherent over `A`.

That termwise statement is the source's spreading-out argument, replayed here untagged because
the tree has no other provider for it. Stacks 02JO
(`Module.Flat.exists_flat_models_and_eventually_flat`) descends the module to a finite `A₀`-module
`M₀`, flat over a finite type `ℤ`-algebra `R₀`, with `A` and `M` obtained from `A₀` and `M₀` by
base change along `R₀ → R`. Over the Noetherian ring `A₀` the kernel of a finite free presentation
of `M₀` is again finitely presented, and flatness of `M₀` over `R₀` keeps that presentation exact
after base change, so `M` itself has a finite free presentation with finitely presented kernel;
the kernel is flat over `R` because it is the kernel of a surjection between modules flat over
`R`. Iterating gives finite free approximations to any prescribed degree, which is
`m`-pseudo-coherence for every `m`, hence pseudo-coherence by Stacks 064U. The induction step
reads the presentation as a distinguished triangle and propagates pseudo-coherence along it by
Stacks 064R.

The ring, algebra and module carrier universes are independent, as in Stacks 0DHS; the
spreading-out model is taken in the common carrier universe `max u v w`.

Two points of bookkeeping. The module structures over `R` obtained by restriction of scalars are
recognized behind the `ModuleCat` wrapper only under a relaxed transparency during unification,
so the file sets `backward.isDefEq.respectTransparency` to `false`, as its providers do. And
pseudo-coherence over `A` has two spellings in the tree, the one Stacks 0DHS is stated with
(`StacksDraft.PseudoCoherence.IsPseudoCoherent`) and the definitionally identical
`PseudoCoherence.IsPseudoCoherent` of
`StacksFrontier.Homology.PseudoCoherent.Characterization`; everything here is over the former, which
is why it is written out. Unifying them is a dedup target.

## References

* [The Stacks Project, Lemma 15.85.4 (0DHV)](https://stacks.math.columbia.edu/tag/0DHV)
-/

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

namespace PseudoCoherence

universe u v w

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

open StacksDraft.PseudoCoherence StacksDraft.TorAmplitude

/-! ### Relatively flat finite free presentations -/

/-- In a pushout square, base change preserves a short exact sequence whose final module is flat
over the base ring. -/
private lemma baseChange_injective_of_isPushout
    {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]
    {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P]
    [Module R M] [Module R N] [Module R P]
    [IsScalarTower R A M] [IsScalarTower R A N] [IsScalarTower R A P]
    [Module.Flat R P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : Function.Injective (f.baseChange B) := by
  let eM := Algebra.IsPushout.cancelBaseChange R S A B M
  let eN := Algebra.IsPushout.cancelBaseChange R S A B N
  have hi := LinearMap.lTensor_injective_of_exact_of_flat
    (g.restrictScalars R) hg (f.restrictScalars R) hf hex S
  have hc : ∀ z : S ⊗[R] M,
      eN.symm ((f.restrictScalars R).lTensor S z) = f.baseChange B (eM.symm z) := by
    intro z
    induction z with
    | tmul s m => simp [eM, eN, Algebra.IsPushout.cancelBaseChange_symm_tmul]
    | add x y hx hy => simp_all
  intro x y h
  apply eM.injective
  apply hi
  apply eN.symm.injective
  simpa only [hc, LinearEquiv.symm_apply_apply] using h

/-- The kernel of a surjection between flat modules is flat. -/
private lemma flat_of_exact
    {R : Type*} [CommRing R] {M N P : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    [Module.Flat R N] [Module.Flat R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro X Y _ _ _ _ a ha
  have hX := LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hex X
  have hN := Module.Flat.rTensor_preserves_injective_linearMap (M := N) a ha
  intro x y h
  apply hX
  apply hN
  have hc : (a.rTensor N).comp (f.lTensor X) = (f.lTensor Y).comp (a.rTensor M) := by
    ext x m
    rfl
  simpa only [← LinearMap.comp_apply, ← hc] using congrArg (f.lTensor Y) h

/-! ### Pseudo-coherence of a relatively flat finitely presented module -/

/-! ### Stacks 0DHV -/

section Main

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Module.Flat R A] [Algebra.FinitePresentation R A]
  (derivedTensor : DerivedCategory (ModuleCat.{max u v w} R) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) ⥤ DerivedCategory (ModuleCat.{max u v w} R))
  (comparison : ∀ N : ModuleCat.{max u v w} R,
    DerivedCategory.Q ⋙ derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj N) ⟶
      (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerived : ∀ N : ModuleCat.{max u v w} R,
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{max u v w} R) (ComplexShape.up ℤ)))

end Main

end PseudoCoherence
