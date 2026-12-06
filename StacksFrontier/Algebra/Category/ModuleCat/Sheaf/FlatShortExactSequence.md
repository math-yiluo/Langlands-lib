# Short exact sequences of module sheaves on stalks

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space. In `Stacks.SheafOfModules.FlatShortExact`, `toAbPresheaf` and `abStalk` read a structure-sheaf module as a presheaf of abelian groups and take its stalk at x. The stalk has its natural module structure over 𝒪ₓ (`stalkModule`), and `stalkLinearMap` gives the 𝒪ₓ-linear map induced by a morphism of module sheaves. Linearity follows from compatibility with multiplication of germs.

The theorem `stalkShortExact` takes a short exact sequence of structure-sheaf modules. For every x it gives linear maps between the canonical stalk modules which are injective, exact at the middle, and surjective, respectively. The proof takes the actual stalk maps of the two arrows. The underlying abelian-group stalk functor preserves finite limits and finite colimits, using `toSheafColim` and `forgetStalkColim` for the colimit assertions, and the resulting short exactness transports to the linear maps.

The ringed space is `RingedSpace.{u, u}`, one universe throughout. The module docstring also defines stalkwise flatness and states that it passes to extensions and kernels in a short exact sequence (Tag 05NK); neither is in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.1.6 | `stalkLinearMap` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatShortExactSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 10 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 5 others belong to declarations left out.
