# Nonvanishing loci of homogeneous sections

Module `StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In `Stacks.AmpleFiniteAvoidance`, `grading` is the internal grading of the section ring by the images of the homogeneous summands. `nvLocus` takes a homogeneous section to the locus where its germ is nonzero in the residue-field fibre. For invertible L, `nvOpen` realizes this as an open with underlying set `nvLocus` (`coe_nvOpen`).

For homogeneous sections `s, t` of possibly different nonnegative degrees, `nvLocus_mul` gives `X_st = X_s ∩ X_t`, using the multiplication law on fibre nonvanishing for an invertible module. The ideals of sections, the primality of the vanishing ideal and the main theorem producing one section nonvanishing on a finite set, all announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleFiniteAvoidance/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 5 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
