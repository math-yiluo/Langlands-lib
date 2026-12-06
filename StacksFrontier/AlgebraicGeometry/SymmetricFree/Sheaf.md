# Symmetric powers of free module sheaves

Module `StacksFrontier.AlgebraicGeometry.SymmetricFree.Sheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring presheaf on a site, `freeObjι` inserts the generators of the free module presheaf on a constant index set I. `isColimitFreeObjCofan` exhibits this presheaf as the coproduct of I copies of the unit presheaf: maps out are determined by the images of the generators, with naturality checked on those sections.

When abelian-group weak sheafification exists and detects its local equivalences by local bijectivity, `sheafifyFreeObjIso` takes this coproduct to the free module sheaf, using preservation of colimits and the sheafification counit on the unit. `SectionwiseBasis.sheafifyIso` does the same for a compatible choice of sectionwise bases. For a commutative ring sheaf with the stated forgetful sheaf condition, `sheafifiedSymmetricPieceFreeIso` gives the n-th piece of the symmetric algebra of a free sheaf as free on degree-n monomials. It combines compatibility of symmetric pieces with sheafification and the sectionwise monomial basis. Here n is nonnegative and I need not be finite.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricFree/Sheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SymmetricFree.freeObjι_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
