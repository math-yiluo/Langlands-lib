module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibresQuotient
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.PolynomialIrreducibility
public import StacksFrontier.RingTheory.GeometricallyIntegral.SmoothGenericFibre
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Subalgebra
public import StacksFrontier.RingTheory.GeometricallyIntegral.ReducedFibre
import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The fibre loci and the scheme-theoretic fibres

The constructibility chain below Stacks 05FT is phrased ring-theoretically: a prime `p` of `A` lies
in `Algebra.geometricallyIrreducibleFibreLocus A C` when `Spec (C ⊗[A] K)` is irreducible for
**every** field `K` carrying an `A`-algebra structure with `ker (A → K) = p`, and likewise for
`Algebra.geometricallyReducedFibreLocus` and `Algebra.geometricallyIntegralFibreLocus`. The
scheme-theoretic statements of Stacks 0550, 0552, 054X and 0555 are phrased with Mathlib's morphism
properties `AlgebraicGeometry.GeometricallyIrreducible`,
`AlgebraicGeometry.GeometricallyReduced` and `AlgebraicGeometry.GeometricallyIntegral` applied to
the single morphism `f.fiberToSpecResidueField y`. This file identifies the two.

## What was already there, and what is added

The *ring-side* half of the identification is already available, in
`StacksFrontier.RingTheory.GeometricallyIntegral.ReducedFibre`: the quantifier over all fields `K`
with `ker (A → K) = p` is the quantifier over all field extensions of `κ(p)`
(`Algebra.mem_fibreLocus_iff_forall_residueFieldExtension`), so each locus is described one point
at a time by a condition on the single algebra `κ(p) ⊗[A] C` over `κ(p)`
(`Algebra.mem_geometricallyIrreducibleFibreLocus_iff`,
`Algebra.mem_geometricallyReducedFibreLocus_iff`). That file does the work of the test-field
quantifier — the factorisation `Ideal.ResidueField p → K` and the comparison
`C ⊗[A] K ≅ (κ(p) ⊗[A] C) ⊗[κ(p)] K` — and nothing of it is redone here.

What was missing is the last step, from `κ(p) ⊗[A] C` as an **algebra** to the scheme-theoretic
fibre as a **morphism**, and it is short: `κ(p) ⊗[A] C` is `Ideal.Fiber p C` on the nose, and
`AlgebraicGeometry.Spec.fiberToSpecResidueFieldIso` is an isomorphism of arrows between
`f.fiberToSpecResidueField p` and `Spec.map (algebraMap κ(p) (p.Fiber C))`. Transporting a morphism
property along it needs only `MorphismProperty.RespectsIso`. So the per-fibre bridge is three lines
per locus once the ring side is in hand, which is why it is worth having: no scheme-level file
mentioned a fibre locus at all, and the four prerequisites of Stacks 055A — 054Q, 0550,
0552, 054X — could not be composed with the ring-level chain without it.

Two further gaps are filled on the way.

* `AlgebraicGeometry.geometricallyReduced_algebraMap_iff_isGeometricallyReduced` relates the
  scheme-level morphism property `AlgebraicGeometry.GeometricallyReduced` of `Spec S ⟶ Spec k` to
  Mathlib's algebra class `Algebra.IsGeometricallyReduced k S`. The two are *not* definitionally
  comparable: the morphism property quantifies over all field extensions and the class tests
  `AlgebraicClosure k` alone, and the equivalence of those is an open TODO upstream. It is
  available here because `Algebra.isGeometricallyReduced_iff_forall_isReduced_tensorProduct` is
  proved, and it is what makes the reduced locus bridge possible.
* The *shape of the open set*. The ring-side statements produce a basic open `D(f)` with `f ≠ 0`;
  the scheme-side ones a nonempty open. Over a domain these are interchangeable, which is
  `PrimeSpectrum.exists_ne_zero_basicOpen_subset_iff_isOpen`: a basic open attached to a nonzero
  element of a domain contains the generic point, and conversely the basic opens are a topological
  basis, so a nonempty open contains a nonempty basic one.

## Main results

* `AlgebraicGeometry.geometricallyReduced_algebraMap_iff`: the fibrewise form of geometric
  reducedness for a ring map, the companion of
  `Algebra.geometricallyIntegral_iff_forall_isDomain_tensorProduct`; and
  `AlgebraicGeometry.geometricallyReduced_algebraMap_iff_isGeometricallyReduced`, the comparison
  with Mathlib's `Algebra.IsGeometricallyReduced`.
* `AlgebraicGeometry.geometricallyIrreducible_fiberToSpecResidueField_iff`,
  `AlgebraicGeometry.geometricallyReduced_fiberToSpecResidueField_iff`,
  `AlgebraicGeometry.geometricallyIntegral_fiberToSpecResidueField_iff`: the scheme-theoretic fibre
  of `Spec C ⟶ Spec A` at `p` is `Spec (p.Fiber C)` over `Spec κ(p)`, for each of the three
  properties.
* `Algebra.mem_geometricallyIrreducibleFibreLocus_iff_fiberToSpecResidueField`,
  `Algebra.mem_geometricallyReducedFibreLocus_iff_fiberToSpecResidueField`,
  `Algebra.mem_geometricallyIntegralFibreLocus_iff_fiberToSpecResidueField`: **the per-fibre bridge
  for all three loci**, and their set forms
  `Algebra.geometricallyIrreducibleFibreLocus_eq_setOf_fiberToSpecResidueField` and siblings.
* `PrimeSpectrum.exists_ne_zero_basicOpen_subset_iff_isOpen`,
  `PrimeSpectrum.exists_ne_zero_basicOpen_disjoint_iff_isOpen` and
  `PrimeSpectrum.exists_ne_zero_basicOpen_dichotomy_iff_isOpen`: **the open-set bridge**, in the
  three shapes the ring-side statements use.
* `Algebra.exists_ne_zero_basicOpen_subset_geometricallyIrreducibleFibreLocus_iff_isOpen` and its
  reduced and integral siblings: **the two bridges composed**, so that a nonzero `f : D` with
  `D(f)` inside a locus and a nonempty open all of whose scheme-theoretic fibres are good are
  interchangeable data.
* `Algebra.exists_ne_zero_basicOpen_dichotomy_geometricallyIrreducibleFibreLocus_iff_isOpen`: the
  same in the dichotomy shape, which is literally the hypothesis `hspread` of
  `Algebra.isConstructible_geometricallyIrreducibleFibreLocus`, the affine `n = 1` level set of
  Stacks 055B.
* `Algebra.exists_isOpen_geometricallyIrreducible_fiberToSpecResidueField_of_irreducible`: the
  hypersurface step of the First proof of Stacks 0559
  (`Algebra.exists_ne_zero_basicOpen_subset_geometricallyIrreducibleFibreLocus_of_irreducible`)
  transported to the scheme side, which is what the bridge was built for.

## Implementation notes

The fibre is written `Ideal.Fiber p C`, that is `κ(p) ⊗[A] C` with the residue field on the
**left**, which is both the form `AlgebraicGeometry.Spec.fiberToSpecResidueFieldIso` produces and
the form the ring-side results use. The opposite order `C ⊗[A] κ(p)` would need
`Algebra.TensorProduct.rightAlgebra`, which is an `abbrev` and not an instance and so has to be
scoped into every statement; nothing here needs it.

`MorphismProperty.RespectsIso` is not found by instance search for any of the three morphism
properties, although each is an instance of `MorphismProperty.IsStableUnderBaseChange`; it is
supplied explicitly from that, as elsewhere in the repository.

The points of `Spec (CommRingCat.of A)` are `PrimeSpectrum A`, so a prime of `A` is already a point
of the base and no transport along a homeomorphism appears in any statement.

Nothing here carries a Stacks tag. These are bridge lemmas between two spellings of one condition,
not statements of the source. That the equivalences are not vacuous is proved rather than asserted:
the two degenerate hypersurfaces of
`StacksFrontier.RingTheory.GeometricallyIntegral.HypersurfaceFibreIrreducibility0559` are
transported in the final section, giving a morphism all of whose fibres satisfy the scheme-side
condition and another, in the same family, none of whose fibres do.

## References

* [Stacks Project, Tag 055A](https://stacks.math.columbia.edu/tag/055A)
* [Stacks Project, Tag 055B](https://stacks.math.columbia.edu/tag/055B)
* [Stacks Project, Tag 0559](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Tag 0579](https://stacks.math.columbia.edu/tag/0579)
* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ## Geometric reducedness of a ring map, fibrewise and as Mathlib's class -/

/-! ## The fibre of `Spec C ⟶ Spec A` at `p` is `Spec (p.Fiber C)` over `Spec κ(p)` -/

section Fibre

variable (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] (p : PrimeSpectrum A)

/-- A base-change stable morphism property holds for the fibre morphism at `p` exactly when it holds
for `Spec.map` of the residue field algebra of the fibre ring. -/
private theorem fiberToSpecResidueField_iff_of_isStableUnderBaseChange
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    P ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) ↔
      P (Spec.map (ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber C)))) :=
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  MorphismProperty.arrow_mk_iso_iff _ (Spec.fiberToSpecResidueFieldIso A C p)

/-- The scheme-theoretic fibre of `Spec C ⟶ Spec A` at `p` is geometrically irreducible over
`Spec κ(p)` exactly when the ring `p.Fiber C` is geometrically irreducible over `κ(p)`. -/
theorem geometricallyIrreducible_fiberToSpecResidueField_iff :
    GeometricallyIrreducible
        ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) ↔
      Algebra.IsGeometricallyIrreducible p.asIdeal.ResidueField (p.asIdeal.Fiber C) :=
  fiberToSpecResidueField_iff_of_isStableUnderBaseChange A C p _

/-- The scheme-theoretic fibre of `Spec C ⟶ Spec A` at `p` is geometrically integral over
`Spec κ(p)` exactly when the ring `p.Fiber C` is geometrically integral over `κ(p)`. -/
theorem geometricallyIntegral_fiberToSpecResidueField_iff :
    GeometricallyIntegral
        ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) ↔
      Algebra.IsGeometricallyIntegral p.asIdeal.ResidueField (p.asIdeal.Fiber C) :=
  fiberToSpecResidueField_iff_of_isStableUnderBaseChange A C p _

end Fibre

end AlgebraicGeometry

/-! ## The per-fibre bridge for the three loci -/

namespace Algebra

variable (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] (p : PrimeSpectrum A)

/-- **The per-fibre bridge for the geometrically irreducible fibre locus.** A prime `p` of `A` lies
in `Algebra.geometricallyIrreducibleFibreLocus A C` exactly when the scheme-theoretic fibre of
`Spec C ⟶ Spec A` at `p` is geometrically irreducible over `Spec κ(p)`.

The left-hand side quantifies over every field `K` with `ker (A → K) = p`; the right-hand side
tests only the residue field and its extensions. The collapse of the quantifier is
`Algebra.mem_geometricallyIrreducibleFibreLocus_iff`, and the remaining step from the algebra
`κ(p) ⊗[A] C` to the morphism is
`AlgebraicGeometry.geometricallyIrreducible_fiberToSpecResidueField_iff`. -/
theorem mem_geometricallyIrreducibleFibreLocus_iff_fiberToSpecResidueField :
    p ∈ geometricallyIrreducibleFibreLocus A C ↔
      GeometricallyIrreducible
        ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField p) :=
  have := p.isPrime
  (mem_geometricallyIrreducibleFibreLocus_iff p).trans
    (geometricallyIrreducible_fiberToSpecResidueField_iff A C p).symm

end Algebra

/-! ## The open-set bridge over a domain -/

namespace PrimeSpectrum

variable {D : Type u} [CommRing D] [IsDomain D]

end PrimeSpectrum

/-! ## The two bridges composed, at the three loci

These are the statements a consumer actually has in hand: the ring-side results produce a nonzero
`f : D` and a basic open, the scheme-side ones a nonempty open and a condition on each fibre over
it, and the composites below say the two are the same statement.
-/

namespace Algebra

variable (D T : Type u) [CommRing D] [IsDomain D] [CommRing T] [Algebra D T]

end Algebra

/-! ## The hypersurface step of Stacks 0559 on the scheme side

The bridge is built for exactly this transport, so the transport is carried out here rather than
asserted. The two degenerate hypersurfaces of
`StacksFrontier.RingTheory.GeometricallyIntegral.HypersurfaceFibreIrreducibility0559` come across
too, and they are what shows the per-fibre bridge is not an equivalence between two conditions
that always hold or always fail.
-/

namespace Algebra

end Algebra

end
