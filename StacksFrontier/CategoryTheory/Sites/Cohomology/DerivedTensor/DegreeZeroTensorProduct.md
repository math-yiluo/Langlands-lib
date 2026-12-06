# Cohomology of derived tensor for sheaves in single degrees

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DegreeZeroTensorProduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with all universes equal, assuming only sheafification of abelian groups and the local-bijection condition, `exists_flat_resolution` gives a termwise-flat complex zero in positive degrees and a quasi-isomorphism to a module sheaf placed in degree zero.

Assuming further a derived category and the additivity and totalization hypotheses on the sheaf tensor, for a supplied derived tensor datum T and module sheaves F and G, `nonempty_homologyZeroTensorIso` identifies H⁰ of their derived tensor in degree zero with the ordinary sheaf tensor F ⊗ G. It uses a flat resolution of F, the one-sided comparison for a K-flat factor, and right exactness of tensoring with G. The theorem `nonempty_homologyOneTensorSingleOneIso` places G in degree one and obtains the same ordinary tensor in H¹ by shift compatibility. These statements assert existence of isomorphisms, not a separately packaged natural isomorphism of bifunctors.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/DegreeZeroTensorProduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
