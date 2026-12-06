# Fibre maps from commutative squares

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BaseChangeFiberMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A commutative square from fU : U → V to f : X → S with horizontal maps j and i induces `restrictedFiberMap` from the fibre at t of fU to the fibre at i(t) of f, using κ(i(t)) → κ(t). `restrictedFiberMap_fiberι` records compatibility with the inclusions into the total spaces.

`baseChangeFiberMap` is this map for the canonical pullback, with projection identity `baseChangeFiberMap_comp_fiberι`. If the residue-field map at the point of the new base is an isomorphism, `isIso_baseChangeFiberMap` gives an isomorphism of fibres: their comparison is a base change of the corresponding isomorphism of spectra.

The module docstring also lists the compatibility with the residue-field map of i and an open-immersion statement for squares of open immersions; the file contains neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BaseChangeFiberMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.restrictedFiberMap_comp_fiberToSpecResidueField`, `AlgebraicGeometry.restrictedFiberMap_isOpenImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
