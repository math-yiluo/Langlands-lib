module

public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
public import StacksFrontier.RingTheory.Flat.GenericFlatness
public import StacksFrontier.RingTheory.Flat.ShortExact
public import StacksFrontier.AlgebraicGeometry.Morphisms.FinitePresentationPoint
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Generic compatibility of the scheme-theoretic image with base change

Over a reduced Noetherian base `T`, a morphism `f : X ⟶ Y` of schemes of finite presentation
over `T` becomes compatible with arbitrary base change after shrinking `T` to a nonempty open
subscheme. This is the generic step of the proof of [Stacks, Tag 0H41]; the stratification of the
lemma is obtained from it by Noetherian induction.

The argument follows the Stacks text. Over an integral affine base with affine source and target
the question is the algebraic one of Stacks 0H40: after inverting one nonzero element of the base
ring, the target algebra and the cokernel of the algebra map become flat, and then the kernel
ideal commutes with base change. An affine cover of the source is handled by replacing the source
with the disjoint union of the cover, which has the same scheme-theoretic image; an affine cover
of the target is handled one piece at a time, and the finitely many good opens of the base are
intersected. Finally a reduced Noetherian base contains a nonempty integral affine open, which
reduces the general case to the integral affine one.

## Main results

* `Stacks.GenericFlatness.exists_good_open_of_isAffine`: the integral affine case with affine
  source and target.
* `Stacks.GenericFlatness.exists_good_open_of_isAffine_target`: the integral affine case with
  affine target and quasi-compact source.
* `Stacks.GenericFlatness.overPullbackOpenCover`: the base change of an open cover of the target.
* `Stacks.GenericFlatness.exists_good_open_of_isIntegral`: the integral affine case.
* `Stacks.GenericFlatness.exists_good_open_of_isReduced`: the reduced Noetherian case.

## References

* [Stacks Project, Tag 0H41](https://stacks.math.columbia.edu/tag/0H41)
* [Stacks Project, Tag 0H40](https://stacks.math.columbia.edu/tag/0H40)
* [Stacks Project, Tag 051T](https://stacks.math.columbia.edu/tag/051T)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace Stacks.GenericFlatness

/-! ### Finite presentation and base change -/

/-- Finite presentation over the base is stable under base change. -/
theorem finitePresentation_pullback {S T : Scheme.{u}} (g : T ⟶ S)
    (X : Over S) (hX : FinitePresentation X.hom) :
    FinitePresentation ((Over.pullback g).obj X).hom := by
  obtain ⟨hlfp, hqc, hqs⟩ := hX
  change LocallyOfFinitePresentation (pullback.snd X.hom g) ∧
    QuasiCompact (pullback.snd X.hom g) ∧ QuasiSeparated (pullback.snd X.hom g)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### The integral affine case -/

/-! ### Covers of the source and of the target -/

/-! ### The reduced Noetherian case -/

end Stacks.GenericFlatness

end
