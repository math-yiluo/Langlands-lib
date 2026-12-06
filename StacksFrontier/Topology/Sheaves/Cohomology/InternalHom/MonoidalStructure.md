# Symmetric monoidal complexes of modules on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.MonoidalStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space (`RingedSpace.{u, u}`). `Complexes X` names the category Comp(Mod(𝒪_X)) of cochain complexes of 𝒪_X-modules. `symmetricMonoidalComplexes X` (Tag 0FP8) is a term of the structure `SymmetricMonoidalComplexes X.sheaf`: a monoidal structure on Comp(Mod(𝒪_X)) with a symmetry, together with the facts that its tensor bifunctor is the total complex of the sheaf tensor product (`tensor_eq_total`) and that its unit is 𝒪_X in degree zero (`unit_eq_structureSheaf`), and with the auxiliary data they need (sheafification, biproducts, additivity of the tensor product, existence of total complexes). It is the ringed-site construction of Tag 0FPQ applied to the site of opens of X with the sheaf `X.sheaf`; nothing is proved in the file.

The construction is partly EGA 0 4.1.5. The module docstring also lists a name for Mod(𝒪_X) and the monoidal and symmetric structures exposed separately; the file does not contain them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FP8](https://stacks.math.columbia.edu/tag/0FP8) | `symmetricMonoidalComplexes` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.5 | `symmetricMonoidalComplexes` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/MonoidalStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.MonoidalComplexes.Mod`, `Stacks.Cohomology.MonoidalComplexes.cochainComplexMonoidalCategory`, `Stacks.Cohomology.MonoidalComplexes.cochainComplexSymmetricCategory`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
