# The total module of a graded module presheaf and its sheafification

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UngradedRealizationModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a ring presheaf, `A` a graded algebra of `R`-module presheaves and `M` a graded module over it. The structure `Stacks.GradedModule` specifies a restriction-compatible, `R`-bilinear right action of an algebra section of degree `i` on a module section of degree `n`, with result in degree `n+i`. The associativity and unit laws use heterogeneous equality to compare the corresponding degrees. The index type has decidable equality and is an additive commutative monoid.

For graded-commutative data in the sense of `Stacks.GradedAlgebra.IsCommutative` (ordinary commutativity, without a sign), `moduleTotal` makes the direct sum `Total` of the module components a left module over the total ring. The graded action and its laws provide a direct-sum module structure; `incl_smul_incl` computes the action on homogeneous sections. The formula `structureMap_smul` identifies the original scalar action with restriction along the structure map. Restriction is semilinear (`totalRestrict_smul`), giving `totalPresheafMod`.

On a site, `GeneratesHomogeneous` asks that a fixed finite family of homogeneous sections generate each homogeneous section locally over the slice, with coefficients in the total ring. The lemma `exists_sieve_combination` extends this to arbitrary total sections by induction on finite sums and intersection of covering sieves, so the family generates `totalPresheafMod` (`generates_totalPresheafMod`). The theorem `isFiniteType_totalPresheafMod` gives finite type when such families exist on the members of a `CoversTop` family.

For a `ℤ`-graded module sheaf over a commutative graded algebra sheaf, read as presheaf data by `toPresheafGradedModule`, `SheafOfModules.GradedModule.ungradedSheaf` sheafifies the total presheaf module along the ring sheafification unit. The map `toUngradedSheaf` is the module unit, and `ungradedIncl` takes a homogeneous section to its image there. This part uses one section universe, ring sheafification, weak abelian-group sheafification, and the corresponding local-bijectivity characterizations. The module docstring also describes the universal property of the total module and a lift out of `ungradedSheaf`; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UngradedRealizationModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 63 declarations of the source file 40 are kept. The 23 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
