# A bounded test for K-injectivity

Module `StacksFrontier.Homology.Injectives.KInjective.Criterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category `C`, `isKInjective_of_small_boundedAbove_acyclic` tests a termwise injective cochain complex `I` against only bounded-above acyclic complexes whose terms have at most `acyclicComplexSizeBound` subobjects (cardinality measured in the Grothendieck universe). If every map from each such complex to `I` is null-homotopic, then `I` is K-injective, so maps from all acyclic complexes are null-homotopic.

For a map `M → I` with `M` acyclic, order partial null-homotopies on acyclic subcomplexes by extension. Exact filtered colimits make unions of chains acyclic and compatible components glue. If the maximal domain is proper, the nonzero acyclic quotient contains a nonzero small bounded-above acyclic subcomplex. Pulling it back enlarges the domain; termwise injectivity extends the current homotopy components, and the test hypothesis null-homotopes the residual map on that small quotient. This contradicts maximality. Termwise injectivity is a separate assumption from the vanishing test.

The module docstring also announces a variant with the hypothesis stated in the homotopy category; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079L](https://stacks.math.columbia.edu/tag/079L) | `isKInjective_of_small_boundedAbove_acyclic` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/KInjective/Criterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 37 declarations of the source file 36 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Injectives.isKInjective_of_injective_of_small_boundedAbove_acyclic`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
