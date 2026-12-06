# The image subobject of a module map

Module `StacksFrontier.Algebra.Homology.SpectralSequence.HomologicalFiltration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of modules over a ring `R`, the submodule corresponding to the categorical image subobject of `f` is the range of the underlying linear map: `CochainComplex.Tor.subobjectModule_imageSubobject`.

The proof factors `f` through its image subobject. The morphism onto that image is an epimorphism of modules and hence surjective, so composing with it does not change the range of the image inclusion. The ring `R` need not be commutative.

The module docstring still describes homologically indexed filtered complexes, their spectral sequences and convergence; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/HomologicalFiltration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 114 declarations of the source file 1 are kept. The 113 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
