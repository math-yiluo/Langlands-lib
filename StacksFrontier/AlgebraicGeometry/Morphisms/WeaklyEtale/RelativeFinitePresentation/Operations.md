# Epimorphisms of quasi-coherent sheaves on affine opens

Module `StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.RelativeFinitePresentation.Operations`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The private lemma `epi_app_of_isAffineOpen` proves that an epimorphism between quasi-coherent sheaves of modules gives a surjection on sections over any affine open. It restricts the epimorphism to the spectrum of the section ring of the open. The equivalence between quasi-coherent sheaves there and modules preserves epimorphisms, and module epimorphisms are surjective. The section restriction isomorphisms carry the resulting surjectivity back to the original affine open. The relative finite-presentation operations mentioned in the module comment are not supplied here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/Operations.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 1 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
