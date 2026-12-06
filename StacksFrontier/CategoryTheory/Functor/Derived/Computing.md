# A class of objects computing a right derived functor

Module `StacksFrontier.CategoryTheory.Functor.Derived.Computing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a saturated multiplicative system with a left calculus of fractions. Suppose every object maps by S to some object of a chosen class I and F inverts S-arrows between objects of I. Then, by `rightDerived_everywhereDefined_and_computes`, F is right derivable along S (the right derived value exists everywhere in the essential-constancy sense), and every object of I computes it (`F.ComputesRightDerived S X`).

The proof restricts the category `X/S` of S-arrows out of each object X to the non-full subcategory `JISObj S I X` of arrows ending in I, with connecting arrows in S. The inclusion is final and the subcategory is filtered (`rightCore_JISincl_final`, `rightCore_JIS_isFiltered`); the filteredness uses saturation to keep connecting arrows in S. F sends every arrow of this subcategory to an isomorphism, so the value at any of its objects is a colimit of the restricted diagram, preserved by every functor (`IsoInverting.constIsColimit`, `IsoInverting.preserves_isColimit`); by finality it extends to a colimit of the whole diagram over `X/S` that every functor `Hom(W, −)` preserves (`rightCore`). Applying the covariant Hom criterion gives essential constancy, and the identity index supplies the computation criterion on I.

The module docstring also announces the dual statement for left derived functors; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06XN](https://stacks.math.columbia.edu/tag/06XN) | `rightDerived_everywhereDefined_and_computes` | (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Functor/Derived/Computing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 77 declarations of the source file 40 are kept. The 37 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 7 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
