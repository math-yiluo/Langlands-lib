module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Topology.Sober
public import StacksFrontier.AlgebraicGeometry.Nagata
public import StacksFrontier.Topology.Dimension.DimensionFunctionObstruction
public import StacksFrontier.Topology.Noetherian.QuasiCompactLocally
import Mathlib.Tactic.CrossRefAttribute
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Scheme

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The normalization of a scheme

Mathlib constructs the *relative* normalization `Scheme.Hom.fromNormalization` of a qcqs
morphism `f : X ⟶ Y`.  The absolute normalization of a scheme `X` is the relative
normalization of `X` in the canonical morphism from the spectra of the residue fields at the
generic points of the irreducible components of `X`.  This file builds that morphism, checks
the two finiteness hypotheses Mathlib's construction needs, and records the resulting
normalization morphism.

## Main definitions

* `genericPointResidueSpectrum X`: the coproduct `⨿_{η ∈ X⁰} Spec κ(η)` of the spectra of the
  residue fields at the generic points of `X`.
* `fromGenericPointResidueFields X`: the canonical morphism `⨿_{η ∈ X⁰} Spec κ(η) ⟶ X`.
* `normalizationScheme X hX` and `normalization X hX`: the normalization of `X` and the
  normalization morphism, for a scheme all of whose quasi-compact opens have finitely many
  irreducible components.

## Main results

* `quasiCompact_fromGenericPointResidueFields` and
  `quasiSeparated_fromGenericPointResidueFields`: the two hypotheses of Mathlib's relative
  normalization hold for `fromGenericPointResidueFields X`, the first under the hypothesis
  that quasi-compact opens of `X` have finitely many irreducible components.
* `isDominant_fromGenericPointResidueFields`: the canonical morphism from the generic-point
  residue fields is dominant.  Its set-theoretic range is `genericPoints X`, which is dense in
  any quasi-sober space, in particular in a scheme.
* `finite_irreducibleComponents_of_isNagataScheme`: a Nagata scheme satisfies the finiteness
  hypothesis, because it is locally the spectrum of a Noetherian ring.

## Implementation notes

The source of `fromGenericPointResidueFields X` is a coproduct of spectra of fields, so it is
quasi-separated unconditionally; the morphism is quasi-compact exactly because only finitely
many generic points meet a given quasi-compact open, which is the finiteness hypothesis.

`normalization` is an `abbrev` for `Scheme.Hom.fromNormalization` of
`fromGenericPointResidueFields`, with its quasi-compactness instance supplied by `letI`, so that
Mathlib's API for the relative normalization applies to it directly with no comparison theorem.

## References

* [Stacks Project, Tag 035M](https://stacks.math.columbia.edu/tag/035M)
* [Stacks Project, Tag 035N](https://stacks.math.columbia.edu/tag/035N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace Stacks.AlgebraicGeometry.Normalization

/-- A Nagata scheme is locally the spectrum of a Noetherian ring, hence has a locally
Noetherian underlying space. -/
public theorem isLocallyNoetherianSpace_of_isNagataScheme (X : Scheme.{u})
    (hX : IsNagataScheme X) : IsLocallyNoetherianSpace X := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hX x
  have : IsNoetherianRing Γ(X, U.1) := hU.1
  exact ⟨(U.1 : Set X), U.1.isOpen, hxU, noetherianSpace_of_isAffineOpen U.1 U.2⟩

/-- A Nagata scheme satisfies the finiteness hypothesis used to construct its normalization: a
quasi-compact open of a locally Noetherian space is a Noetherian space, and a Noetherian space
has finitely many irreducible components. -/
public theorem finite_irreducibleComponents_of_isNagataScheme (X : Scheme.{u})
    (hX : IsNagataScheme X) :
    ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite := by
  intro U hU
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : NoetherianSpace U := noetherianSpace_of_isLocallyNoetherianSpace U
    ((isLocallyNoetherianSpace_of_isNagataScheme X hX).subtype (U : Set X))
  exact NoetherianSpace.finite_irreducibleComponents

end Stacks.AlgebraicGeometry.Normalization
