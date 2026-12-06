# The Čech bicomplex of a complex of presheaves of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.FunctorialQuasiIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let (X, 𝒪) be a ringed space and 𝒰 an open covering (`CechOpenCover`) of an open U ⊆ X, all in one universe. The file works with presheaves of 𝒪-modules (`Modules O`), with values in 𝒪(U)-modules.

- `cechComplexIntFunctor`: the Čech complex functor of Tag 01EJ, extended by zero from degrees in ℕ to degrees in ℤ; it is additive (`cechComplexIntFunctor_additive`).
- `cechZeroInclusion F`: the inclusion Ȟ⁰(𝒰, F) → Č⁰(𝒰, F) of degree-zero Čech cohomology into the degree-zero cochains, through the identification of H⁰ with the cycles in degree 0.
- `cechBicomplex J`: for a ℤ-graded complex J• of presheaves of modules, the double complex with (q, p) term the Čech p-cochains of J^q, obtained by applying `cechComplexIntFunctor` termwise.

These are presheaf versions: the namespace `Stacks.Cohomology.CechDerived` has a `cechComplexIntFunctor` and a `cechBicomplex` of the same names for sheaves of modules. The module docstring announces the functorial quasi-isomorphism of Tag 01EN, the derived functor RȞ⁰(𝒰, −), the two augmentations and the identification with an injective resolution; the file holds only the three constructions above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/FunctorialQuasiIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 4 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
