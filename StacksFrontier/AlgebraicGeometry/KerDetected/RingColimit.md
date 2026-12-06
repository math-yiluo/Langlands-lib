# Kernel in a pushout of rings along a surjection

Module `StacksFrontier.AlgebraicGeometry.KerDetected.RingColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a pushout square of commutative rings with edges f : A →+* B, g : A →+* C, h : B →+* E and k : C →+* E, if f is surjective, `ker_eq_map_of_isPushout_of_surjective` identifies the kernel of k with `Ideal.map g (RingHom.ker f)`, the extension to C of ker f. Commutativity gives one containment. For the other, B maps to the quotient of C by the extended ideal, because every element of B lifts to A and elements of ker f vanish in the quotient. The quotient map therefore factors through the pushout. The results on filtered colimits of rings announced in the module docstring, the joint surjectivity of the cocone maps and the kernel of the induced morphism, are not in this file.

Stacks Project, Tag 0CNQ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/KerDetected/RingColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.GoodDiagramKer.exists_ι_app_eq`, `AlgebraicGeometry.GoodDiagramKer.ker_desc_eq_iSup_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
