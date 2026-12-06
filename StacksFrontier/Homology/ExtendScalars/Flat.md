# Flat base change preserves finite limits of modules

Module `StacksFrontier.Homology.ExtendScalars.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map `f : R →+* S` of commutative rings, `extendScalars_additive` proves additivity of `ModuleCat.extendScalars f`, in independent universes, because `LinearMap.baseChange` is additive. For flat `f` (given as `Fact f.Flat`), `extendScalars_preservesKernel_of_flat` uses flat exactness of tensoring to identify the extended kernel with the kernel of the extended map. `extendScalars_preservesFiniteLimits_of_flat'` deduces finite-limit preservation from additivity and preservation of kernels. The flatness results take both rings in one universe `u` and the modules in `max v u`. The module docstring also announces preservation of homology and of acyclic cochain complexes, which are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 V 9.1 | `extendScalars_preservesKernel_of_flat` | more general |
| SGA | 3 VIB 11.0 | `extendScalars_preservesKernel_of_flat` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/ExtendScalars/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `acyclic_extendScalarsComplex_of_flat`, `extendScalars_preservesHomology_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
