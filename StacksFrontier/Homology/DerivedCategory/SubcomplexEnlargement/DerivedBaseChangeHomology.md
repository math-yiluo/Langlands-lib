# Filtered colimits and bounds for derived scalar extension

Module `StacksFrontier.Homology.DerivedCategory.SubcomplexEnlargement.DerivedBaseChangeHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a supplied left derived functor of scalar extension along a map of commutative rings, `derivedBaseChangeHomology_preservesFilteredColimits_ulift` says that `Q ⋙ T ⋙ Hⁱ`, applying it to a complex and taking cohomology in a fixed degree, preserves colimits of shape `J` for every small filtered category `J` in `Type (max u v w)`, the universe of the modules. After restriction of scalars the construction is compared with tensoring against a fixed resolution of the target ring as a source module. The degreewise tensor and totalization preserve the relevant colimits, and module cohomology preserves filtered colimits. A universe-lift comparison handles differing ring and module universes.

The lemma `mk_derivedBaseChange_homology_le_ulift` also bounds the cardinality of each resulting cohomology module by any infinite cardinal bounding both rings and all terms of the input complex. A bounded-cardinality free resolution and the tensor total provide that estimate.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/DerivedBaseChangeHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 42 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SubcomplexEnlargement.projResComplex_isStrictlyLE`, `Stacks.SubcomplexEnlargement.projResComplex_projective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
