# Sections of a kernel on a scheme

Module `StacksFrontier.AlgebraicGeometry.QcohLimits.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism φ : M ⟶ N of sheaves of modules on a scheme X, the sections of its kernel over any open W are the kernel of the map on sections over W. The file also provides linear maps on sections with scalars taken on a larger open.

- `sectionsFunctor` takes sections over W in abelian groups and preserves finite limits and zero morphisms. `kernelSectionsIso` identifies the sections of the categorical kernel of φ with the additive subgroup of sections killed by φ, with the forward map given by the kernel inclusion on sections.
- `injective_app_kernel_ι` and `exact_app_kernel` give injectivity of that inclusion on sections and exactness at Γ(M, W) of the pair of maps on sections induced by `kernel.ι φ` and φ.
- `appₗ` gives the linear map on sections over U. For W contained in U, `appOfLEₗ` gives the map on sections over W as a Γ(X, U)-linear map, the sections over W being Γ(X, U)-modules by restriction of scalars along Γ(X, U) ⟶ Γ(X, W). `app_naturality` gives compatibility with restriction.
- For modules over a commutative ring, `kerEquivOfExact` turns an injective linear map whose image is the kernel of a second map into a linear equivalence onto that kernel.

Finite-limit preservation follows from the underlying presheaf functor and evaluation. The kernel comparison then identifies sections with the concrete kernel in abelian groups.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QcohLimits/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
