module

public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.RingTheory.CompleteIntersection.Smooth
public import StacksFrontier.RingTheory.Syntomic.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Smooth ring maps are locally standard smooth and syntomic

Let `R → S` be a smooth ring map. Then `Spec(S)` is covered by standard opens `D(g)` with each
`S_g` standard smooth over `R`, and `R → S` is syntomic. The cover is
`Algebra.Smooth.exists_span_eq_top_isStandardSmooth`. For syntomicity: `R → S` is flat and of
finite presentation, and each fibre `κ(p) ⊗_R S` is smooth over the field `κ(p)`, hence a local
complete intersection over `κ(p)` by Lemma 00T5.

## References

* [Stacks Project, Tag 00TA](https://stacks.math.columbia.edu/tag/00TA)
-/

@[expose] public section

namespace Algebra.Smooth

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- A smooth algebra is syntomic. -/
theorem syntomic [Smooth R S] : Syntomic R S where
  isLocalCompleteIntersection_fiber p _ := isLocalCompleteIntersection_of_smooth _ _

end Algebra.Smooth
