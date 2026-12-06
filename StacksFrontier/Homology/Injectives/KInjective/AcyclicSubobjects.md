# Acyclic complexes, subobject preimages, and exact colimits

Module `StacksFrontier.Homology.Injectives.KInjective.AcyclicSubobjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a short exact sequence of cochain complexes in an abelian category, `acyclic_middle_of_shortExact` and `acyclic_right_of_shortExact` give acyclicity of the middle and right terms when the other two are acyclic, by the long exact homology sequence. `acyclic_of_filtered_colimit` proves that the colimit of acyclic complexes is acyclic when the specified colimits exist and are exact. Evaluation computes the colimit degreewise, and exactness is applied to the diagrams of three adjacent terms.

For a monomorphism \(Y\to Z\) and subobject \(T\subseteq Z/Y\), `pullbackPreimage_shortExact` identifies its preimage as an extension of \(T\) by \(Y\). The lemmas `subobject_le_pullback_of_comp_zero` and `subobject_le_pullback_of_comp_zero_subobject` use the pullback universal property to place a subobject killed by a map inside the preimage of another subobject.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/KInjective/AcyclicSubobjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
