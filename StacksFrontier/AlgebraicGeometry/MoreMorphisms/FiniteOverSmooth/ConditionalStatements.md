# Propositions for the finite-over-smooth proof chain

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ConditionalStatements`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file names six statements as propositions for use as hypotheses. `Statement0570` is the regular quasi-finite slice at a closed Cohen–Macaulay point of a fibre. `Statement055P` and `Statement055R` say that the union of the fibrewise connected components through a section (`ConnectedAlongSection`) is locally constructible (f locally of finite presentation, quasi-compact, quasi-separated), respectively open (f flat, of finite presentation, with geometrically reduced fibres). `Statement057I` gives a geometrically connected fibre of a flat, finitely presented family with geometrically reduced fibres and a nonempty finite locally free multisection a quasi-compact open neighbourhood whose nonempty fibres are geometrically connected. `Statement055W`, for a flat morphism of finite presentation with geometrically reduced fibres, and `Statement057J`, for a normal morphism of finite presentation, spread a geometrically connected, respectively geometrically irreducible, open of a fibre, after an affine elementary étale base change, to a quasi-compact open with geometrically connected, respectively geometrically integral, fibres whose trace on the fibre over the distinguished point is the given open. These are definitions of the statements, not proofs of them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/ConditionalStatements.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
