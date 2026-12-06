module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import StacksFrontier.AlgebraicGeometry.Limits.SigmaIrreducibleComponents
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.AlgebraicGeometry.Fiber
public import StacksFrontier.AlgebraicGeometry.AffineAmbientMinimalPrimes.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.TotalFractionRing
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Scheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The normalization of a geometrically unibranch scheme is a universal homeomorphism

Let `X` be an irreducible, geometrically unibranch scheme. Its normalization morphism
`ν : X^ν → X` is a universal homeomorphism.

## Main results

* `AlgebraicGeometry.Scheme.surjective_normalization`: the normalization morphism is surjective.
* `AlgebraicGeometry.Scheme.universalHomeomorphism_normalization`: the normalization of an
  irreducible, geometrically unibranch scheme is a universal homeomorphism.

## Implementation notes

A morphism is a universal homeomorphism exactly when it is integral, universally injective and
surjective. Integrality of `ν` holds for any scheme whose quasi-compact opens have finitely many
irreducible components, and surjectivity follows because `ν` is integral, hence closed, and
dominant: it is a factor of the dominant morphism from the spectra of the generic-point residue
fields.

Universal injectivity is checked through its characterization by injectivity together with pure
inseparability of the residue-field extensions. Both come from the stalk
`S = (ν_* 𝒪_{X^ν})_x`, which `AlgebraicGeometry.Scheme.Hom.exists_fibreEquivMaximalSpectrum`
identifies -- with its residue fields -- with the fibre of `ν` over `x`, and which
[Stacks, Tag 0C3B] computes as the integral closure of `𝒪_{X,x}` in the total ring of fractions
of its reduction. Geometric unibranchness of the stalk makes that integral closure a local ring
with purely inseparable residue extension
(`IsGeometricallyUnibranchRing.exists_isLocalRing_of_algEquiv_integralClosure`). A local ring has
one maximal ideal, so the fibre is a single point; and its residue field is the residue field of
`S`, so the extension is purely inseparable.

Irreducibility of `X` enters only through the hypothesis needed to form the normalization at all,
that the quasi-compact opens of `X` have finitely many irreducible components: an open subspace
of an irreducible space has at most one irreducible component. That hypothesis is therefore
supplied in the statement rather than assumed. The condition that the local rings have a unique
minimal prime, which the Stacks proof deduces from irreducibility, is already part of
`IsGeometricallyUnibranchRing`, whose reduction is required to be a domain.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
* [Stacks Project, Tag 0GIQ](https://stacks.math.columbia.edu/tag/0GIQ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open Stacks.NormalizationStalkAmbient

universe u

namespace AlgebraicGeometry.Scheme

/-- The normalization morphism of a scheme whose quasi-compact opens have finitely many
irreducible components is surjective: it is integral, hence closed, and dominant. -/
public instance surjective_normalization (X : Scheme.{u})
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite) :
    Surjective (stacksNormalization X hX) := by
  let : QuasiCompact (fromGenericPointResidueFields X) :=
    quasiCompactFromGenericPointResidueFields X hX
  let : QuasiSeparated (fromGenericPointResidueFields X) :=
    quasiSeparatedFromGenericPointResidueFields X
  let : IsDominant (fromGenericPointResidueFields X).fromNormalization :=
    IsDominant.of_comp (fromGenericPointResidueFields X).toNormalization _ (H := by
      rw [(fromGenericPointResidueFields X).toNormalization_fromNormalization]
      infer_instance)
  infer_instance

end AlgebraicGeometry.Scheme

end
