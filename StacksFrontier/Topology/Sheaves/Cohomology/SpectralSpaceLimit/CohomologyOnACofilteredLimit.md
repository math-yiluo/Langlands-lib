# Lifting an injective resolution into a complex of injective objects

Module `StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.CohomologyOnACofilteredLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category, G an object with an injective resolution I, T an ℕ-indexed cochain complex in C all of whose terms are injective, and g : G → T⁰ with g ≫ d⁰ = 0. `descToComplex` is a map of complexes from I to T, and `ι_comp_descToComplex` shows that its degree-zero component extends g along the augmentation G → I⁰. This is the comparison theorem for injective resolutions with only the target required to have injective terms; no uniqueness statement is made.

The construction goes degree by degree. `descToComplexZero` extends g along the monomorphism G → I⁰ by injectivity of T⁰ (`ι_comp_descToComplexZero`); `descToComplexOne` is obtained from exactness of I in degree zero and injectivity of T¹, and `descToComplexOne_comm` is the first commuting square; the higher components come from exactness of I in each degree. `single₀X G` writes G as the degree-zero term of the single complex, so that the monomorphism instance for the augmentation applies.

The instance `hasSheafifyOpensMax` provides sheafification for abelian sheaves with coefficients in `AddCommGrpCat.{max u w}` on the opens of a space in `TopCat.{u}`.

The module docstring describes systems of abelian sheaves on cofiltered limits of spectral spaces, the cocones and maps on cohomology for Tag 0A37 and the preservation of injectives by pushforward; the file holds none of these. It also calls the lift `InjectiveResolution.descToComplex`, while the declaration is `Stacks.Cohomology.SpectralLimit.descToComplex`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/SpectralSpaceLimit/CohomologyOnACofilteredLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 59 declarations of the source file 10 are kept. The 49 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
