# Boundedness and derived Hom out of the unit

Module `StacksFrontier.RingTheory.Dualizing.Complexes.Uniqueness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A dualizing complex `K` over a Noetherian commutative ring `A` is cohomologically bounded (`Dualizing.IsDualizingComplex.bounded`): its finite injective dimension gives a bounded complex of injectives isomorphic to `K`, so `K` lies in both halves of the standard t-structure. `Dualizing.isBoundedBelow_of_bounded` turns cohomological boundedness of an object of `D(R)`, for any ring `R`, into `DerivedCategoryB.IsBoundedBelow`.

Three isomorphisms identify derived Hom out of the unit with the identity:

- `Dualizing.derivedHomUnitIso`: `RHom(𝟙, M) ≅ M`, for the image in `D(R)` of the monoidal unit of cochain complexes; by Yoneda, from the hom equivalence of `StacksDraft.DerivedHom.derivedHomAdjunction` and the right unitor of the derived tensor product.
- `Dualizing.derivedHomRingIso`: the same with `R` placed in degree 0; it is `derivedHomUnitIso`.
- `Dualizing.derivedHomULiftRingIso`: for `M` in `D(A)` with modules in universe `max u v`, derived Hom of `derivedHomAdjunctionOverRing A` out of `ULift A` in degree 0 is isomorphic to `M`; proved through the scalar equivalence between `A`-modules and `ULift A`-modules and `derivedHomRingIso` over `ULift A`.

The module docstring announces the uniqueness of dualizing complexes up to an invertible object (Stacks Tag 0A7F); the file does not prove it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Complexes/Uniqueness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 5 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
