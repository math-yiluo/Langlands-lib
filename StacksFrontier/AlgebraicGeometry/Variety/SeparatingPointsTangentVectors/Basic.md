# Residue field maps at closed points over an algebraically closed field

Module `StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be algebraically closed and `X →[f] Y → Spec k` have locally finite-type composite. For a closed point `x ∈ X`, `isIso_residueFieldMap_of_isClosed` proves that `κ(f(x)) → κ(x)` is an isomorphism. It is injective as a field map, and its composite with `k → κ(f(x))` equals the canonical isomorphism `k → κ(x)`, giving surjectivity. Local finite type is required of the composite, not separately of either arrow, and no closedness assumption on `f(x)` is needed.

The module docstring announces the separation conditions of Tag 0E8S and the injectivity and closed-immersion results built on them; those are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 1 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
