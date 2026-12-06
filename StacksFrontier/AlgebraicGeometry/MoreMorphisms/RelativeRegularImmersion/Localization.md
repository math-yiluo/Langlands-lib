# Transport of regular sequences and flat quotients at a prime

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.AlgebraicGeometry`, `isRegular_map_algebraMap_iff` equates regularity of a list on a module with regularity after mapping the list into a compatibly acting algebra, since the scalar actions on the module agree.

Let A → B be a ring map, q a prime of B above p, O a localization at q, I an ideal of B, and P = pO. Given a finite family d in IO which is regular modulo P and generates IO modulo P, `exists_mem_isRegular_fibre_atPrime` lifts it up to units to a family c in I. Its images generate the same ideal as d in O and form a regular sequence modulo P. In B_q, the images of c give regularity modulo pB_q and generation of IB_q modulo pB_q. The proof clears denominators by units, preserves regularity and spans under these changes, and transports through the canonical localization isomorphism and its quotient. `flat_quotient_map_atPrime_of_abstract` uses the corresponding A-linear quotient isomorphism to transfer flatness over A from O/IO to B_q/IB_q.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
