# The closure of a selected generic component

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.GenericComponentClosure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sectioned morphism with reduced target and a generic point η of the whole target, `genericComponentClosureIdeal` cuts out the closure in the source of the image of the selected connected component in the generic fibre, with reduced closed subscheme structure. The image of the section lies in that closure by specialization, so, the target being reduced, the section lifts to the closed subscheme, which becomes a sectioned morphism (`genericComponentClosure`).

The fibre of a closed subscheme is identified with the trace of that subscheme on the ambient fibre by `idealSheafFiberHomeo`. At η the resulting fibre is the selected component; it is connected (`genericComponentClosure_connectedSpace`), and the section gives a rational point, so `genericComponentClosure_geometricallyConnected` gives geometric connectedness when the morphism is locally of finite type and quasi-compact; these make the selected component closed in the generic fibre. The file also records base change of sectioned morphisms and the compatibility of the selected locus with base change, and shows that if the restriction of f over an open V of the target is geometrically connected, then every fibre over a point of V is connected (`connectedSpace_fiber_of_geometricallyConnected_restrict`).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 4.2 | `locus_baseChange` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/GenericComponentClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ConnectedAlongSection.genericComponentClosure_f`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
