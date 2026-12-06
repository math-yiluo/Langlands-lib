# Power torsion in injective modules

Module `StacksFrontier.Algebra.Module.InjectiveHull.Basic.IndecomposableInjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be an injective module over a commutative Noetherian ring `R`. The file proves both assertions of [Stacks Project, Tag 08XW](https://stacks.math.columbia.edu/tag/08XW):

- `Module.injective_iSup_torsionBy_pow`: for any element `f` of `R`, the submodule of elements killed by some power of `f` is injective.
- `Module.injective_primaryComponent`: for any ideal `J`, the submodule of elements killed by some power of `J` is injective.

For the first assertion, put `E = I[f^∞]` and suppose it has a proper essential extension inside `I`. For an element `x` of the extension outside `E`, the ideal of scalars carrying `x` into `E` is finitely generated. A uniform power of `f` kills the products of its generators with `x`. Then that power times `x` is still outside `E`, but has no nonzero multiple in `E`, contradicting essentiality. The internal criterion for injectivity now applies.

For the second assertion, choose finitely many generators of `J`. The ideal-power torsion submodule is the intersection of their individual power-torsion submodules: if each generator has a power in the annihilator of an element, then some power of the ideal is contained in that annihilator. The injectivity argument iterates the first assertion inside the previous injective intersection. None of these statements assumes that `I` is indecomposable. The module docstring also describes the classification of indecomposable injective modules, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08XW](https://stacks.math.columbia.edu/tag/08XW) | `injective_iSup_torsionBy_pow` | part (1) |
| [08XW](https://stacks.math.columbia.edu/tag/08XW) | `injective_primaryComponent` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 2 IV 2.2 | `injective_iSup_torsionBy_pow` | principal ideal case |
| SGA | 2 IV 2.2 | `injective_primaryComponent` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/InjectiveHull/Basic/IndecomposableInjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 7 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
