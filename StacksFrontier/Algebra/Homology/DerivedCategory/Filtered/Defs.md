# Filtrations from diagrams and degreewise finiteness

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Filtered.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram D in a category C and a natural transformation η : D ⟶ const X whose components are monomorphisms, `Filtration.ofDiagram` forms a filtration of X by the monomorphisms ηᵢ. Naturality gives the transition maps in the category of monomorphisms into X, and their uniqueness gives the functor laws. `ofDiagram_diagram` and `ofDiagram_ι` recover the input diagram and inclusion.

`IsDegreewiseFinite` for a decreasing integer-indexed filtration of a homological complex requires, in each degree, an index where the inclusion is an isomorphism and an index where the filtered term is zero. The indices may depend on the degree; a single pair working for the whole complex is stronger. The filtered derived category discussed in the module docstring is not constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Filtered/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 4 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
