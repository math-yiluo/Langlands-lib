# Geometrically integral algebras

Module `StacksFrontier.RingTheory.GeometricallyIntegral.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an algebra over a field, geometric integrality can be formulated using its affine scheme or tensor products with extension fields.

`Algebra.IsGeometricallyIntegral k S` abbreviates Mathlib’s geometric integrality of Spec S → Spec k. For a field k and a commutative k-algebra S, `Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct` says that this holds exactly when the tensor product of S and K over k is a domain for every extension field K.

The file also defines `GeometricallyIntegral` by the tensor-product test and `GeometricallyIrreducible` by irreducibility of the prime spectrum after each field extension. `geometricallyIntegral_iff_irreducible_and_reduced` says that the tensor-product version of integrality is equivalent to `GeometricallyIrreducible` and `GeometricallyReduced` together.

The instance `AlgebraicGeometry.IsIntegral.isClosedUnderIsomorphisms` records that being an integral scheme is invariant under isomorphism. The comparison identifies the scheme pullback with the spectrum of the tensor product and uses the characterization of integral affine schemes by domains. The decomposition applies `isDomain_iff_irreducibleSpace_and_isReduced` over each test field and uses tensor symmetry to match the order of factors in the reducedness predicate.

The scheme-based abbreviation and its criterion place k, S, and the test fields in one universe. The direct tensor predicates and the decomposition theorem allow independent universes for all three. Irreducibility includes nonemptiness and the domain condition includes nontriviality.

## References

Stacks Project, Tag 030S and Tag 037L for the component properties and Tag 0G31 and Tag 0G32 for scheme-theoretic geometric irreducibility.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05DX](https://stacks.math.columbia.edu/tag/05DX) | `Algebra.IsGeometricallyIntegral` |  |
| [05DY](https://stacks.math.columbia.edu/tag/05DY) | `geometricallyIntegral_iff_irreducible_and_reduced` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 4.6.2 | `Algebra.IsGeometricallyIntegral` | affine, special case |
| SGA | 6 XII 1.2 | `Algebra.IsGeometricallyIntegral` | special case |
| EGA | IV 4.6.2 | `GeometricallyIntegral` | affine, special case |
| SGA | 6 XII 1.2 | `GeometricallyIntegral` | special case |
| EGA | IV 4.5.2 | `GeometricallyIrreducible` | (c), special case |
| EGA | IV 4.5.9 | `GeometricallyIrreducible` |  |
| EGA | I 1.1.13 | `isDomain_iff_irreducibleSpace_and_isReduced` | reduced rings |
| EGA | IV 4.6.14 | `geometricallyIntegral_iff_irreducible_and_reduced` | special case |
| EGA | IV 4.6.2 | `geometricallyIntegral_iff_irreducible_and_reduced` | affine, special case |
| SGA | 3 XIX 2.1 | `geometricallyIntegral_iff_irreducible_and_reduced` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/GeometricallyIntegral/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 10 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
