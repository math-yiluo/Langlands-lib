# Closed points over an algebraically closed field are rational

Module `StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If X is locally of finite type over an algebraically closed field k, via f : X ⟶ Spec k, then every closed point x of X is k-rational: `AlgebraicGeometry.isRationalPoint_of_isClosed` gives `IsRationalPoint f x`. Since {x} is closed, Spec κ(x) → X is a closed immersion, so its composite with f is locally of finite type and κ(x) is a finitely generated k-algebra. Being a field, it is then finite over k, hence integral, and algebraic closedness makes the map k → κ(x) bijective.

The incidence variety of lines over (Y ∖ Z) × Z, its dimension bound and the other results announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Intersection/Projections/OffDiagonalIncidenceVariety.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 34 declarations of the source file 1 are kept. The 33 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
