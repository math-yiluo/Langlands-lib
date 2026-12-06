# Semilinear symmetric powers and their graded comparison

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For commutative rings R and S, a semilinear map M ⟶ N over φ : R ⟶ S induces the ring map `SymmetricAlgebra.mapₛₗ`, extending φ on scalars and the given map on generators. It preserves degree and is compatible with composition and identities. Restriction to the degree-n submodule gives `SymPow.symMapₛₗ`, and applying this to restriction maps gives the presheaf `PresheafOfModules.symPow` of sectionwise symmetric powers. Its sections are Symⁿ of the sections of F, by the identity (`symPowSections`), and by `symPowSections_map_prod_ι` restriction along f sends a product of generators ι(sᵢ) to the product of the ι(F.map f sᵢ).

For an R-linear map into a ring whose multiplication is R-bilinear, `SymmetricAlgebra.liftComm` requires only pairwise commutation of the images, since they generate a commutative subalgebra. Given a degree-one map into a graded presheaf algebra with this property, `liftTotal` extends it to a ring map into the direct-sum ring. Then `cmpSections` restricts to degree n in the source and projects to degree n in the target. It sends a product of n generators to the corresponding homogeneous product by `cmpSections_prod_ι`. These products span the degree-n piece; `SymPow.ext_of_prod_ι`, naturality of the generator map and `homogeneousProd_naturality` prove `cmpSections_naturality`. The comparison is built for any graded algebra with a pairwise commuting degree-one generator, with modules in universe `max w a` (`w` the ring universe); the assertion of Stacks Tag 01CG that it becomes an isomorphism after sheafification is not proved here.

The module docstring also announces the comparison bundled as a morphism of presheaves of modules, its version for a sheaf of graded algebras with its value on products of generators, and the agreement of `SheafOfModules.GradedAlgebra.ringSheafOfIsSheaf` with `Sheaf.toRingCat`; none of these is in this file. Of the sheaf part only `ringSheafOfIsSheaf` is kept: a presheaf of commutative rings whose underlying presheaf of rings is a sheaf, read as a sheaf of rings.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.1 | `mapₛₗ` | partial |
| EGA | II 1.7.2 | `mapₛₗ` |  |
| EGA | II 4.1.2 | `mapₛₗ` | special case |
| EGA | II 1.7.1 | `mapₛₗ_eq_comp` | partial |
| EGA | II 1.7.14 | `exists_liftComm` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerSheafification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 42 are kept. The 5 left out are not needed by the results for which the extract is made: `SheafOfModules.GradedAlgebra.incl_symPowCmp_prod_ι`, `SheafOfModules.GradedAlgebra.ringSheafOfIsSheaf_eq_toRingCat`, `SheafOfModules.GradedAlgebra.symPowCmp`, `Stacks.GradedAlgebra.cmp`, `Stacks.GradedAlgebra.cmp_app`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `SymmetricAlgebra.ringHom_ext` is `SymmetricAlgebra.stacks_ringHom_ext` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
