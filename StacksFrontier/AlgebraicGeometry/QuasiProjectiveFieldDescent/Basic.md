# The map of spectra of a field extension

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveFieldDescent.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For fields `k, K` with a k-algebra structure on K, `extensionMap` is the morphism `Spec K → Spec k` induced by the structure map. `faithfullyFlat_extensionMap` proves that this morphism is surjective, flat and quasi-compact. A nonzero vector space over a field is faithfully flat, and faithful flatness of the ring map gives flatness and surjectivity on spectra. Quasi-compactness follows because the map is between affine schemes.

No finiteness or separability of `K/k` is assumed. The module docstring describes the descent of quasi-projectivity along a field extension (Stacks Tag 0BDE) and its steps; those results are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.7.3 | `faithfullyFlat_extensionMap` | (iii) |
| EGA | IV 4.4.1 | `faithfullyFlat_extensionMap` | partial |
| EGA | IV 8.1.2 | `faithfullyFlat_extensionMap` | partial |
| EGA | IV 9.1.3 | `faithfullyFlat_extensionMap` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveFieldDescent/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.QuasiProjectiveFieldDescent.AmpleFieldDescent`, `Stacks.QuasiProjectiveFieldDescent.HasAmpleModule`, `Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isAffine`, `Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine`, `Stacks.QuasiProjectiveFieldDescent.isQuasiProjective_of_fieldExtension`, `Stacks.QuasiProjectiveFieldDescent.isQuasiProjective_of_hasAmpleModule_of_isAffine`, `Stacks.QuasiProjectiveFieldDescent.locallyOfFiniteType_of_baseChange`, `Stacks.QuasiProjectiveFieldDescent.quasiCompact_of_baseChange`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
