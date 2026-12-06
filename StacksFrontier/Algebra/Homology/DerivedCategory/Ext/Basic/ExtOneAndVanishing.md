# Derived morphisms across separated cohomology ranges

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Basic.ExtOneAndVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category with a derived category. If X has cohomology in degrees ≤a and Z in degrees ≥a, `DerivedCategory.bijective_homologyFunctor_map_of_isLE_of_isGE` identifies Hom(X,Z) with Hom(Hᵃ(X),Hᵃ(Z)) by taking cohomology. The proof truncates X to degrees ≥a and Z to degrees ≤a using the factorization properties of the t-structure. Both truncation maps induce isomorphisms in degree a by the cohomology exact sequence of the truncation triangles. The two truncated objects are concentrated in degree a, where the cohomology functor gives the bijection.

`DerivedCategory.bijective_homologyFunctor_shiftMap_of_isLE_of_isGE` takes X supported in degrees ≤a and Y supported in degrees ≥b. For n+a=a′≤b, taking Hᵃ gives a bijection from `DerivedCategory.Ext X Y n`, the maps X ⟶ Y[n], to Hom(Hᵃ(X),Hᵃ′(Y)). This uses the preceding result after shifting Y and the cohomology shift comparison. If a′<b the target is trivial. The shift index n is an integer; this is not Mathlib's natural-number-indexed Ext of objects of C. The module docstring also announces results on extension classes of short exact sequences, projective dimension and Ext in negative degrees; they are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06XS](https://stacks.math.columbia.edu/tag/06XS) | `bijective_homologyFunctor_shiftMap_of_isLE_of_isGE` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Basic/ExtOneAndVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 6 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 6 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
