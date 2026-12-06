# Restriction to an open subspace and the total tensor complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.RestrictionToAnOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space (`RingedSpace.{u, u}`) and U an open subset, with open immersion j_U : U ⟶ X (`openSubspaceInclusion X U`).

- `pullbackOpenImmersion_preservesZeroMorphisms`: the pullback j_U^* of sheaves of modules preserves zero morphisms, as an additive functor (an instance).
- `restrictMapComplexIso`: on cochain complexes, restriction of 𝒪_X-modules to U is isomorphic to degreewise pullback along j_U. Both functors on modules are left adjoint to pushforward along j_U, hence isomorphic (`restrictModulesIsoPullback`), and the isomorphism is applied degreewise.
- `restrictComplexTensorIso`: for any two complexes K and L of 𝒪_X-modules, Tot(K ⊗_{𝒪_X} L)|_U ≅ Tot(K|_U ⊗_{𝒪_X|_U} L|_U), with no hypothesis on K or L. It composes the previous isomorphism with `pullbackTensorComplexIsoOfIsIso`, the compatibility of pullback along any morphism of ringed spaces with total tensor complexes (Tags 079U and 01CD).

The statement of `restrictComplexTensorIso` mentions only restriction (`restrictComplex`) and the total tensor complex (`tensorComplex`); the open immersion appears only in the proof. The module docstring also announces the version for the derived tensor product at K-flat representatives and the K-flatness of the restricted tensor complex; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/RestrictionToAnOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.RestrictionTensor.derivedTensorRestrictIsoOfKFlat`, `Stacks.Cohomology.RestrictionTensor.kFlat_restrictComplex_tensorComplex`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
