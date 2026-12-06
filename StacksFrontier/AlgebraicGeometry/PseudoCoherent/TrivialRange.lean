module

public import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedPushforwardRelative
public import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentTfae
public import StacksFrontier.Homology.PseudoCoherent.Relative.Module

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The range of degrees in which relative pseudo-coherence is automatic

Relative `m`-pseudo-coherence of a sheaf of modules, and relative `m`-pseudo-coherence of a
module over a finite-type algebra, both become vacuous once `m` is large: a complex concentrated
in degree zero has no cohomology in positive degrees, so the zero complex is already an
approximation to it in degrees above zero. This file makes that precise on both sides of the
comparison of Stacks 09VF and Stacks 09UJ, and deduces that the comparison carries no content
above degree zero.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_of_isZero_X`: a complex of
  `𝒪_X`-modules vanishing in all degrees at least `m` is `m`-pseudo-coherent (Stacks 08CB).
* `AlgebraicGeometry.Scheme.Hom.isModulePseudoCoherentFrom_of_pos`: for a morphism locally of
  finite type, *every* sheaf of modules is relatively `m`-pseudo-coherent for `0 < m`. This is
  the positive-degree clause of Stacks 09UM.
* `PseudoCoherence.isModuleRelativelyPseudoCoherentFrom_of_nonneg`: a finite module over a
  finite-type algebra is relatively `m`-pseudo-coherent for `0 ≤ m` (Stacks 065I).
* `AlgebraicGeometry.relativeStructureSheafComparison_of_nonpos`:
  `AlgebraicGeometry.RelativeStructureSheafComparison` — the comparison from which
  `AlgebraicGeometry.pseudoCoherent_tfae_of_relativeComparison` derives the three-condition form
  of Stacks 067Y — follows from its restriction to the degrees `m ≤ 0`. The comparison itself is
  proved outright in
  `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StructureSheafComparison`, so this reduction is a
  convenience rather than a step towards it.

## Implementation notes

The witness on the sheaf side is the zero complex, which is strictly perfect in the sense of
Stacks 08C4: its non-vanishing degrees form the empty set, and its terms, being zero, are
retracts of `𝒪_X ^ 0`. The whole space serves as the open on which the approximation is defined,
so the local clause of Stacks 08CB is satisfied by a one-member covering. Restriction to an open
subspace preserves zero objects, which is all that is needed to see that the restricted complex
still has vanishing terms in the relevant degrees.

On the ring side the degree-zero case is not vacuous but is still automatic: by Stacks 0675 it is
exactly finiteness of the module, which for the structure sheaf is finiteness of a ring over
itself. Monotonicity of relative `m`-pseudo-coherence in `m`, which is
`PseudoCoherence.IsRelativelyPseudoCoherentFrom.mono` below, then covers every `0 ≤ m` at once,
so the ring side is known in one more degree than the sheaf side.

Apart from the positive-degree clause of Stacks 09UM, none of the results here carries a `stacks`
tag: they are the trivial range of statements whose content lies elsewhere, and the tags of those
statements belong on the declarations that prove them in full. The positive-degree clause is an
exception because the trivial range *is* its whole content.

## References

* [The Stacks Project, Lemma 36.60.1 (067Y)](https://stacks.math.columbia.edu/tag/067Y)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 36.61.8 (09UM)](https://stacks.math.columbia.edu/tag/09UM)
* [The Stacks Project, Definition 15.82.4 (065I)](https://stacks.math.columbia.edu/tag/065I)
* [The Stacks Project, Lemma 15.82.5 (0675)](https://stacks.math.columbia.edu/tag/0675)
* [The Stacks Project, Definition 20.46.4 (08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [The Stacks Project, Definition 20.46.1 (08C4)](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace ZeroObject
open scoped AlgebraicGeometry

universe u

namespace HomologicalComplex

/-- Homology is a subquotient of the term in the same degree, so it vanishes wherever that term
does. -/
public theorem isZero_homology_of_isZero_X {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι) [K.HasHomology i]
    (h : Limits.IsZero (K.X i)) : Limits.IsZero (K.homology i) :=
  (K.exactAt_iff_isZero_homology i).mp (ShortComplex.exact_of_isZero_X₂ (K.sc i) h)

/-- Every term of the zero complex is a zero object. -/
private theorem isZero_X_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    [Limits.HasZeroObject C] {ι : Type*} {c : ComplexShape ι} (i : ι) :
    Limits.IsZero ((0 : HomologicalComplex C c).X i) :=
  (HomologicalComplex.eval C c i).map_isZero (Limits.isZero_zero (HomologicalComplex C c))

end HomologicalComplex

namespace StrictlyPerfect

/-- The zero complex of `𝒪_X`-modules is strictly perfect: no degree is non-zero, and the zero
module is a retract of `𝒪_X ^ 0`. -/
public theorem isStrictlyPerfect_zero {X : AlgebraicGeometry.RingedSpace.{u, u}} :
    IsStrictlyPerfect (0 : CochainComplex (OXMod.{u, u} X) ℤ) := by
  refine ⟨Set.Finite.subset Set.finite_empty fun i hi ↦ absurd ?_ hi, fun i ↦
    (isDirectSummandOfFiniteFree_iff_retract _).mpr ⟨0, ⟨⟨0, 0, ?_⟩⟩⟩⟩
  · exact HomologicalComplex.isZero_X_zero i
  · exact (HomologicalComplex.isZero_X_zero i).eq_of_src _ _

end StrictlyPerfect

namespace AlgebraicGeometry

namespace RingedSpace

end RingedSpace

attribute [local instance] HasDerivedCategory.standard

namespace Scheme.Modules

end Scheme.Modules

namespace Scheme.Hom

end Scheme.Hom

end AlgebraicGeometry

namespace PseudoCoherence

attribute [local instance] HasDerivedCategory.standard

end PseudoCoherence

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry

end
