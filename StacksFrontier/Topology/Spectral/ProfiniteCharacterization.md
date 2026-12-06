# Spectral spaces whose quasi-compact opens are closed

Module `StacksFrontier.Topology.Spectral.ProfiniteCharacterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a spectral space. `totallySeparatedSpace_of_qcOpen_isClosed` proves that X is totally separated when every quasi-compact open subset of X is closed. The quasi-compact opens form a basis of X, so the T₀ axiom gives, for distinct points x and y, a quasi-compact open U containing exactly one of them; U is clopen by hypothesis, and U and its complement separate x and y.

`totallyDisconnectedSpace_of_qcOpen_isClosed` and `t2Space_of_qcOpen_isClosed` deduce that X is then totally disconnected and Hausdorff. `totallyDisconnectedSpace_of_t2` shows that a Hausdorff spectral space is totally disconnected: in a Hausdorff space compact sets are closed, so the hypothesis above holds.

The module docstring states the eight equivalent conditions of Tag 0905 and lists results on specializations and profiniteness; the file holds only the four implications above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Spectral/ProfiniteCharacterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 4 are kept. The 9 left out are not needed by the results for which the extract is made: `eq_of_specializes_of_totallyDisconnected`, `isClosed_qcOpen_of_t2`, `isGenericPoint_irreducibleComponent_of_trivial_specialization`, `profinite_iff_t2`, `spectralSpace_profinite_of_t2`, `trivial_specialization_iff_isGenericPoint_irreducibleComponent`, `trivial_specialization_iff_t1Space`, `trivial_specialization_of_isGenericPoint_irreducibleComponent`, `trivial_specialization_of_totallyDisconnected`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
