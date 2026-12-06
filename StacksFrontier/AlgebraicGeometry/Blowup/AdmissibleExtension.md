# Extending a blowup centre away from a prescribed open

Module `StacksFrontier.AlgebraicGeometry.Blowup.AdmissibleExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be quasi-compact and quasi-separated and let `U`, `V` be quasi-compact opens. For an ideal sheaf `I` on `V` whose closed immersion is finitely presented and whose support avoids `U ∩ V`, `exists_idealSheafData_comap_eq` produces an ideal sheaf `J` on `X` with finitely presented closed immersion, support disjoint from `U`, and inverse image on `V` equal to `I`.

The closed subscheme of `I` on `V` is closed also in `U ∪ V`: the closure of its image misses `U`, hence lies in `V`, where the image is closed. Its ideal on the union is unit on `U` and restricts to `I` on `V`. The proof extends this ideal, which is quasi-coherent of finite type, from the quasi-compact open `U ∪ V` to `X` (Tag 01PF) and realizes the extended module compatibly as the ideal of a finitely presented closed immersion. The support calculation on `U ∪ V` and restriction back to `V` give the two required properties.

This is the centre-extension step in Tag 080M, before blowing up. The module docstring also announces the extension of the admissible blowup itself (Tag 080M), which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.4.3 | `exists_module_extension` | special case |
| EGA | I 9.4.7 | `exists_module_extension` | more general |
| SGA | 6 0 2.11 | `exists_module_extension` | more general |
| SGA | 6 IX 1.1 | `exists_idealSheafData_comap_eq_ker` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 10 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Blowup.exists_admissibleBlowup_isPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
