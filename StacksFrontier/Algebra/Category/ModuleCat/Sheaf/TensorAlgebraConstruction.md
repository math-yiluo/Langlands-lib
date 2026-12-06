# Universal properties under graded sheafification

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraConstruction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A morphism `Stacks.GradedAlgebra.Hom` of graded presheaf algebras preserves multiplication degree by degree; `Stacks.GradedAlgebra.UnitalHom` also preserves the unit. `SheafOfModules.GradedAlgebra.restrictScalars` reads a ℤ-graded sheaf algebra over R as such a presheaf algebra over R₀ by forgetting the sheaf conditions and restricting scalars along α : R₀ ⟶ R.obj. The map `restrictUnitalHom` takes a unital homomorphism out of the sheafification `A.sheafify α` back to one out of A into the restricted target by precomposing with the sheafification units.

If α is locally injective and locally surjective and the site has weak sheafification of abelian groups with locally bijective weak equivalences, `isUniversal_sheafify` transfers a degree-one universal property to sheaves. It assumes the chosen generator satisfies the desired predicate after sheafification and that every admissible sheaf generator has a unique extension into the scalar-restricted target before sheafification. It descends the extension degreewise and uses `sheafification_hom_ext_apply` to verify agreement on the generator. For uniqueness it restricts any competing map to recover the unique presheaf extension, then uses uniqueness of descent. `isSymmetricAlgebra_sheafify` is the case of commuting generators: it assumes sectionwise commutation of the generator and the same uniqueness hypothesis for commuting sheaf generators.

`sheafification_section_eq_zero` shows, by lifting along the unit on a covering sieve and separatedness, that a presheaf of modules with only zero sections has a sheafification with only zero sections; `sheafify_piece_eq_zero` is its graded form. For presheaves of modules over a presheaf of commutative rings, with module and ring universes equal, `sheafificationTensorIso_inv_unit_tmul` says that the inverse of the Tag 0GMW comparison sends the unit image of a pure tensor to the image of the tensor of the unit images of its factors; it is deduced from the forward statement.

The module docstring also announces a comparison of sheafified sectionwise tensor powers with tensor powers of sheaves and the tensor- and exterior-algebra cases of the universal property; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraConstruction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 41 declarations of the source file 23 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
