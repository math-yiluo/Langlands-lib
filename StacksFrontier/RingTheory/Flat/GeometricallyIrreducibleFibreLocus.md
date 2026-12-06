# Constructibility of geometrically irreducible affine fibres

Module `StacksFrontier.RingTheory.Flat.GeometricallyIrreducibleFibreLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative Noetherian ring A and a finite type A-algebra C, `Algebra.isConstructible_geometricallyIrreducibleFibreLocus_of_finiteType` shows that the locus `geometricallyIrreducibleFibreLocus A C` in Spec A is constructible. Over a Noetherian ring finite type gives finite presentation, so the scheme-level result that the geometrically irreducible fibre locus of a morphism of finite presentation is locally constructible applies to Spec C → Spec A; an imported comparison identifies that locus with the affine one, and quasi-compactness of Spec A turns local constructibility into constructibility.

`Algebra.projective_of_geometricallyIntegral_fibres_of_isConstructible_reduced` deduces that a flat finitely presented R-algebra S whose fibres S ⊗[R] κ(p) are geometrically integral is projective over R, assuming as a hypothesis `hred` that the geometrically reduced fibre locus of every finite type algebra over a Noetherian ring in the given universe is constructible. It supplies the irreducible half of the constructibility input, not the reduced half. See [Stacks 055B](https://stacks.math.columbia.edu/tag/055B), [0579](https://stacks.math.columbia.edu/tag/0579) and [05FT](https://stacks.math.columbia.edu/tag/05FT).

The module docstring also lists a fibrewise form of geometric irreducibility for a ring map among its main results; the file does not hold it.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 9.7.7 | `isConstructible_geometricallyIrreducibleFibreLocus_of_finiteType` | (i), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/GeometricallyIrreducibleFibreLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Algebra.fibreBaseChangeEquiv`, `Algebra.geometricallyIrreducible_iff_forall_irreducibleSpace_tensorProduct`, `Algebra.isConstructible_geometricallyIntegralFibreLocus_of_isConstructible_reduced`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
