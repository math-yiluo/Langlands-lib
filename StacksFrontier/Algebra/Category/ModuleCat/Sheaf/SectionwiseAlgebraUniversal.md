# Sectionwise universality of the symmetric algebra

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseAlgebraUniversal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a presheaf of modules over a commutative ring presheaf O, D an integer-graded presheaf algebra with pieces Qₙ, and λ : F ⟶ Q₁. The map `tensorAlgebraTotalLift` extends λ on each object to a ring map from the sectionwise tensor algebra to the direct sum of the target pieces; `tensorAlgebraDescAppLin` projects its restriction in degree n onto Qₙ.

If the images of λ commute pairwise, `symmetricAlgebraTotalLift` extends λ from the sectionwise symmetric algebra, without requiring the entire target to be commutative. The lift commutes with restriction and preserves degrees: products of n generators map into Qₙ, and negative source degrees vanish. Projecting to each degree gives the unital homomorphism `symmetricAlgebraDesc`, which carries the degree-one generator to λ. The theorem `existsUnique_unitalHom_symmetricAlgebra` states that it is the unique such homomorphism; uniqueness uses the unit in degree zero and induction on products of generators. For a locally injective and locally surjective map from O to a ring sheaf, if the site has weak sheafification of abelian groups with locally bijective weak equivalences, `isSymmetricAlgebra_sheafify_symmetricAlgebra` carries the universal property to the sheafified algebra and generator, reading a generator of the sheafification along the sheafification unit by `restrictGen`. The module docstring also announces the universal properties of the sectionwise tensor and exterior algebras; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseAlgebraUniversal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 74 declarations of the source file 34 are kept. The 40 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 4 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
