# Derived units on single-term objects and Hom into products

Module `StacksFrontier.RingTheory.LocalCohomology.CechModel.LocalObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Names are in the namespace `Stacks.LocalCohomology`. Let L be an exact additive endofunctor of an abelian category C with a derived category, τ : 𝟭 ⟶ L, and `Dualizing.PowerTorsionBaseChange.derivedUnit L τ` the induced transformation on D(C). `isIso_derivedUnit_app_Q_obj`: if τ is invertible at every term of a complex K, the derived unit is invertible at K, since there it is induced by the termwise map. `isIso_derivedUnit_app_singleFunctor`: if τ is invertible at N, the derived unit is invertible at N placed in any degree; in the other degrees both terms are zero, and `isIso_app_of_isZero` says a natural transformation is invertible at an object where both functors are zero.

`subsingleton_hom_pi`: if every map W → Zⱼ is unique, so is every map into the product of the Zⱼ; `subsingleton_hom_of_iso` transports this along an isomorphism of targets. The module docstring announces orthogonality of modules on which an element acts invertibly (and of finite direct sums of them) to torsion objects; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/CechModel/LocalObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.LocalCohomology.isIso_smul_id_of_isUnit`, `Stacks.LocalCohomology.subsingleton_hom_singleFunctor_directSum`, `Stacks.LocalCohomology.subsingleton_hom_singleFunctor_of_isUnit_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
