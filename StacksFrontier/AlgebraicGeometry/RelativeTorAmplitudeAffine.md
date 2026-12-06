# Local and global finite Tor dimension on a quasi-compact ringed space

Module `StacksFrontier.AlgebraicGeometry.RelativeTorAmplitudeAffine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For X a ringed space whose underlying space is compact (quasi-compact) and E ∈ D(𝒪_X), `locallyHasFiniteTorDimension_iff_hasFiniteTorDimension` proves that locally finite Tor dimension is equivalent to finite Tor dimension. From local finite intervals on a cover, take a finite subcover. Choose a single lower bound and upper bound enclosing the selected intervals, widen each local amplitude to that common interval, then apply locality of Tor amplitude to E. A global interval gives the local condition using the whole space.

The module docstring describes the comparison of Stacks Tag 0DHY between the Tor amplitude of the sheaf attached to a complex of A-modules on Spec A over f⁻¹𝒪_{Spec R} and the Tor amplitude of the complex over R, with its supporting definitions and lemmas; none of these is in the file, which holds only the theorem above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeTorAmplitudeAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 1 are kept. The 43 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
