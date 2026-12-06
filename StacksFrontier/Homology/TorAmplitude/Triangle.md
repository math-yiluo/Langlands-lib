# Tor amplitude for a supplied derived tensoring datum

Module `StacksFrontier.Homology.TorAmplitude.Triangle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring \(R\), `DerivedTensoring` supplies a triangulated endofunctor \(D_M\) of \(D(R)\) for each \(R\)-module \(M\), including its commutation with shift. `HasTorAmplitudeIn` for \(K\) requires \(H^i(D_M K)=0\) for every \(M\) and every \(i\notin[a,b]\). `hasTorAmplitudeIn_of_iso` transfers this condition across an isomorphism in \(D(R)\) by applying \(D_M\) and cohomology. The supplied datum need not be identified with the canonical derived tensor by this definition, and no triangle bound is asserted here. The module docstring announces the three implications of Tag 0655 for distinguished triangles and variants with modules in an independent universe; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/Triangle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 9 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
