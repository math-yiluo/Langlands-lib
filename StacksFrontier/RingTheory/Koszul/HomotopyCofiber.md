# Cones of compositions and Koszul complexes of products

Module `StacksFrontier.RingTheory.Koszul.HomotopyCofiber`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The cone of a composite endomorphism can be recovered up to homotopy from a map between the two individual cones, with a shift on the source. For scalar endomorphisms of a Koszul complex, this compares adjoining a product to adjoining its factors.

## Cone comparison

`Koszul.exists_homotopyEquiv_mappingCone_comp` takes endomorphisms f and g of an integer-indexed cochain complex A in a preadditive category with a zero object and binary biproducts. It produces a map from the cone of f shifted by −1 to the cone of g. The cone of this map is homotopy equivalent to the cone of `g ≫ f`, which applies g first.

The proof inverse-rotates the distinguished triangle of the composite in the homotopy category. It compares the rotated triangle with the cone triangle of its first map and then lifts the resulting isomorphism to a homotopy equivalence of complexes.

## Koszul complexes

- For an R-module E over a commutative ring and a linear functional φ on E, `Koszul.koszulComplex_coprod_smul_id_iso_homotopyCofiber` identifies the Koszul complex of (e, r) ↦ φ(e) + ar with the homotopy cofiber of multiplication by a on the Koszul complex of φ (Tag 0628).
- `Koszul.exists_homotopyEquiv_koszulComplex_coprod_mul_mappingCone` uses that identification for a = f, g and fg. If K(a) denotes the complex for the functional extended by a, it gives a map K(f)[−1] → K(g) whose cone is homotopy equivalent to K(fg).
- `Koszul.exists_homotopyEquiv_koszulComplex_snoc_mul_mappingCone` gives the same statement for K(a) formed by appending a to a finite sequence.

The proof compares the library's explicit cone with Mathlib's homotopy cofiber degree by degree, and checks that extension by zero commutes with the cofiber. The sequence version uses the coordinate equivalence that splits off the last entry.

In the product statements, K(a) is extended by zero to integer-indexed cochains, with homological degree n placed in cohomological degree −n. The shift [−1] is in that convention. The comparisons for products assert existence of homotopy equivalences.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [062A](https://stacks.math.columbia.edu/tag/062A) | `exists_homotopyEquiv_mappingCone_comp` |  |
| [062B](https://stacks.math.columbia.edu/tag/062B) | `exists_homotopyEquiv_koszulComplex_coprod_mul_mappingCone` |  |
| [062C](https://stacks.math.columbia.edu/tag/062C) | `exists_homotopyEquiv_koszulComplex_snoc_mul_mappingCone` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/HomotopyCofiber.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
