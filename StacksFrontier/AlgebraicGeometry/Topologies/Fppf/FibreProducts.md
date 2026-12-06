# Fibre products of size-bounded schemes

Module `StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For any cardinal κ, `schemeSizeBelow_isClosedUnderIsomorphisms` makes size below κ invariant under scheme isomorphism. `schemeSizeBelow_isClosedUnderLimitsOfShape_walkingCospan` gives closure under pullbacks: apply the scheme size estimate to the two sources and transport it across the cospan limit comparison. No cutoff assumptions for constructing a big fppf site are needed for this closure.

For a chosen big fppf site B and contained S, `hasBinaryProducts_bigFppfOver` uses pullbacks and the terminal object of the slice over S to give its binary products. The module docstring also announces named results on fibre products and the final object in the underlying category, the slice and its affine subcategory, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [021U](https://stacks.math.columbia.edu/tag/021U) | `schemeSizeBelow_isClosedUnderLimitsOfShape_walkingCospan` | closure of size-bounded schemes under fibre products |
| [021U](https://stacks.math.columbia.edu/tag/021U) | `CategoryTheory.Limits.createsLimitsOfShapeFullSubcategoryInclusion` | preservation by the big fppf site inclusion |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/Fppf/FibreProducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 3 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BigFppfSite.hasPullbacks_schemes`, `AlgebraicGeometry.createsPullbacks_bigAffineFppfInclusion`, `AlgebraicGeometry.hasPullbacks_bigAffineFppf`, `AlgebraicGeometry.hasPullbacks_bigFppfOver`, `AlgebraicGeometry.isTerminal_mkId_bigFppfOver`, `AlgebraicGeometry.preservesPullbacks_bigAffineFppfToScheme`, `AlgebraicGeometry.preservesPullbacks_bigFppfOverToScheme`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
