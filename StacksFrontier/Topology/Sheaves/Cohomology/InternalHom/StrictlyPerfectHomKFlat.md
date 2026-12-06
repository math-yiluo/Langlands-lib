# Internal Hom into a zero object on a ringed site

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.StrictlyPerfectHomKFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Y be a ringed site (`RingedSite.{u, u, u}`) with sheaf of rings 𝒪 (`Tensor.ringSheaf Y.O`).

- `internalHomSheaf_isZero_of_isZero_target`: if the 𝒪-module B is a zero object, then so is the internal Hom sheaf Hom_𝒪(A, B) (`RingedSite.internalHomSheaf Y A B`) for every A. A section over U is a morphism A|_U → B|_U into the zero object B|_U, hence zero.
- `sheafHomComplex_isZero_of_isZero_target`: if the complex L is a zero object, then so is the internal Hom complex SheafHom^•(E, L) (`(RingedSite.sheafHomComplex Y E L).obj`) for every complex E. Each term is checked to be zero through its components, which are maps into internal Hom sheaves with zero target, by the first result.

No hypothesis is put on E: it need not be strictly perfect or bounded.

The module docstring describes the K-flatness of SheafHom(E, F) for E strictly perfect and F K-flat (Tag 0GM5) and the steps leading to it; none of these is in the file, which holds only the two vanishing statements above. The variables declared at its end for a topological space with a sheaf of rings carry no declaration.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomKFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 2 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.acyclic_of_isZero`, `Stacks.SheafOfModules.acyclic_sheafHomComplex_of_acyclic`, `Stacks.SheafOfModules.diagonalBetter_eq_tensorHomInterchange`, `Stacks.SheafOfModules.isKFlat_sheafHomComplex_of_isKFlat`, `Stacks.SheafOfModules.quasiIso_diagonalBetter_of_isFiniteFreeSummand`, `Stacks.SheafOfModules.quasiIso_zero_of_acyclic`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
