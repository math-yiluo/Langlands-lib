# Extending finite-type quasi-coherent subobjects

Module `StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjectExtension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `X` quasi-compact and quasi-separated, `F` quasi-coherent, and `U ⊆ X` a quasi-compact open, `exists_finiteTypeQuasicoherentSubobject_extension` extends a finite-type quasi-coherent subobject of `F|_U` to one of `F`. Its restriction is isomorphic to the given subobject by an isomorphism commuting with the inclusions into `F|_U`.

Start with a quasi-coherent extension `H` of the given subobject inside `F`, and induct over finitely many affine opens which together with `U` cover `X`, keeping a submodule of `H` that is everything over `U` and quasi-coherent of finite type over the union `W` reached so far. At each step the submodule is first replaced by a quasi-coherent submodule of `H` agreeing with it over `W` and of finite type there; on the next affine open `V` the affine approximation applied over `V ∩ W` gives a finite-type quasi-coherent submodule over `V`, pushed forward to `H`, which contains the previous one over `W` and is contained in it over `V`. Their sectionwise intersection is quasi-coherent and of finite type over `W ∪ V`. Finite type is imposed on the specified subobject over `U`, not on `F`.

`isCompact_preimage_ι_of_quasiSeparatedSpace` is a separate lemma: on a quasi-separated scheme the intersection of two quasi-compact opens, read as an open of the second, is quasi-compact.

The module docstring also lists pointwise finite generation, generating sections of restrictions and further subobject results; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PF](https://stacks.math.columbia.edu/tag/01PF) | `exists_finiteTypeQuasicoherentSubobject_extension` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.4.3 | `exists_finiteTypeSubmodule_of_isAffineOpen` | affine case |
| EGA | I 9.4.6 | `exists_finiteTypeQuasicoherentSubobject_extension` | qcqs case |
| EGA | I 9.4.3 | `exists_finiteTypeQuasicoherentSubobject_extension` | qcqs scheme |
| EGA | I 9.4.7 | `exists_finiteTypeQuasicoherentSubobject_extension` | (b) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/FiniteTypeSubobjectExtension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 20 are kept. The 16 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
