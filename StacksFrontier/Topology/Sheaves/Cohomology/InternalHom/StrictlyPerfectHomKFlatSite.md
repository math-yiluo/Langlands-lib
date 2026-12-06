# K-flatness of SheafHom(E, F) for E strictly perfect, on a ringed site

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.StrictlyPerfectHomKFlatSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed site (`RingedSite.{u, u, u}`) with sheaf of rings 𝒪 (`Tensor.ringSheaf X.O`), and let E be a complex of 𝒪-modules with finitely many nonzero terms (`hE`), each a retract of a finite free module 𝒪^r (`hterm`, `IsFiniteFreeSummand`). These are the strictly perfect conditions, imposed globally on the site.

## Main results

- `acyclic_sheafHomComplex_of_acyclic`: for every acyclic complex T, the internal Hom complex SheafHom^•(E, T) (`sheafHomComplex X E T`) is acyclic. The zero map 0 → T is a quasi-isomorphism, SheafHom^•(E, −) out of such an E preserves quasi-isomorphisms (`homMap_quasiIso_of_isFiniteFreeSummand`), and SheafHom^•(E, 0) is zero by `Stacks.SheafOfModules.sheafHomComplex_isZero_of_isZero_target`.
- `isKFlat_sheafHomComplex_of_isKFlat` (Tag 0GM5, on a ringed site): if F is K-flat (`Stacks.SheafOfModules.IsKFlat X.O F`: Tot(G ⊗ F) is acyclic for every acyclic G), then so is SheafHom^•(E, F). For acyclic G, Tot(G ⊗ F) is acyclic, hence so is SheafHom^•(E, Tot(G ⊗ F)) by the first result; the interchange morphism Tot(G ⊗ SheafHom^•(E, F)) → SheafHom^•(E, Tot(G ⊗ F)) of Tag 0BYT is a quasi-isomorphism for such E (`tensorHomInterchange_quasiIso_of_isFiniteFreeSummand`), so its source is acyclic. `tensorTotalIsoTensorComplex` passes between the total complex `tensorTotal` and the one in the definition of K-flatness.

## Watch for

The instance `X.J.WEqualsLocallyBijective AddCommGrpCat.{u}` named by `letI` in the statement of the K-flatness result is the existing one (`inferInstance`); it is there only to keep instance search within its budget, as the docstring explains. The module docstring refers to a ringed-space form of the result and to a comparison lemma on the space; neither is in the library.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GM5](https://stacks.math.columbia.edu/tag/0GM5) | `isKFlat_sheafHomComplex_of_isKFlat` | on a ringed site |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomKFlatSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
