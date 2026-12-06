# Symmetry and right unit of derived tensor at objects

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DerivedSymmetryAndUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The tensor unit is the structure sheaf in degree zero, represented as a complex by `unitComplex` and as a derived object by `unitObject`. On a small ringed site with the stipulated sheafification and tensor hypotheses and a supplied derived tensor datum, `braidingIso` gives A ⊗ᴸ B ≅ B ⊗ᴸ A. It replaces both factors by K-flat models and uses the graded symmetry on total tensor complexes. The isomorphism `rightUnitIso` uses the degree-zero unit complex and its K-flatness to give A ⊗ᴸ O ≅ A. These are objectwise constraints; no symmetric monoidal structure or coherence axioms are proved here. The derived category is the standard one, `HasDerivedCategory.standard` being a local instance. The module docstring also announces the left unit constraint, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FPT](https://stacks.math.columbia.edu/tag/0FPT) | `braidingIso` | the commutativity constraint at a pair of objects, as an isomorphism; not the monoidal structure and not its coherence axioms |
| [0FPT](https://stacks.math.columbia.edu/tag/0FPT) | `rightUnitIso` | the unit constraint on the right at an object, as an isomorphism; not the monoidal structure and not its coherence axioms |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DerivedSymmetryAndUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso`, `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
