# Cone octahedron for composable admissible monomorphisms

Module `StacksFrontier.Algebra.DifferentialGraded.DerivedCategory.Octahedron`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A strictly commuting square of right differential graded module homomorphisms gives a map of mapping cones, `mappingConeMap`, diagonal on the target and shifted-source coordinates. Compatibility with the cone differential uses precisely the commutativity of the square.

## Main result

`DifferentialGradedModule.octahedron_of_isAdmissibleMono` takes composable homomorphisms α : K ⟶ L and β : L ⟶ M, with admissible monomorphism hypotheses. In the homotopy category it asserts the existence of objects Q₁, Q₂, Q₃ with distinguished triangles on α, βα and β, maps a : Q₁ ⟶ Q₂ and b : Q₂ ⟶ Q₃ satisfying the four commutations of the octahedron axiom, and a distinguished fourth triangle Q₁ ⟶ Q₂ ⟶ Q₃ ⟶ Q₁[1]. The witnesses are the cones C(α), C(βα), C(β) and the induced maps of cones.

The proof uses the mapping cone triangles with the negative cone projections as connecting maps. If g : C(α) ⟶ C(βα) is the first comparison, C(g) is homotopy equivalent to C(β): the collapse map sends ((m,k),(l,j)) to (m,α(k)+l), and its section sends (m,l) to ((m,0),(l,0)). A contracting homotopy proves the composite identity in the homotopy category; a second homotopy identifies the connecting map in the fourth triangle. Thus the fourth triangle is isomorphic to the cone triangle of g.

## Watch for

The named theorem includes the admissibility hypotheses even though its proof does not use them. Its conclusion uses the library's `IsDistinguishedTriangle` predicate; the file does not install a general triangulated-category instance.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09KI](https://stacks.math.columbia.edu/tag/09KI) | `octahedron_of_isAdmissibleMono` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/DerivedCategory/Octahedron.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 13 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.mappingConeMap_apply`, `DifferentialGradedModule.mappingConeModule_d_coordinates`, `DifferentialGradedModule.mappingCone_coordinates_symm_eq_self`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
