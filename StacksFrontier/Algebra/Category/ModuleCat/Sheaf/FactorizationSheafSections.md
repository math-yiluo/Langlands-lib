# Sections of the sheaf of rank-l factorizations

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FactorizationSheafSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings and `M` a sheaf of `R`-modules on a site where their underlying set-valued presheaves are sheaves via the forgetful functors. The object of ambient data is the product of `n` copies of the rings of coefficients, `l` copies of the module and an l × n array of ring entries, all as sheaves of sets. `Stacks.Sheaves.RelationSheaf.factorizationAmbientMk` specifies a section of this product from its component sections. The lemma `sections_factorizationContract_eq_iff` identifies the equalizer condition defining the factorization sheaf with ∑ᵢ Bₖᵢ aᵢ = 0 for every row k, by projecting to each component of the row product.

For a commutative-ring sheaf `O`, with the forgetful compositions for commutative rings to rings, rings to sets, and abelian groups to sets preserving the sheaf condition, `factorizationSheafSectionsEquiv` identifies sections of the equalizer with concrete rank-`l` factorizations. The forward map projects to coefficients, generators and matrix entries; the inverse assembles those into a product section and uses the row equations to land in the equalizer. Projection identities for products and equalizers show the two maps are inverse. `factorizationSheafSectionsEquiv_coeffs`, `factorizationSheafSectionsEquiv_gens` and `factorizationSheafSectionsEquiv_matrix` state that the forward map is given by these projections.

With an explicit commutativity hypothesis on sections, `relationSheafSectionsEquiv_factorizationToRelation` shows that applying the factorization-to-relation map before this identification gives the same relation as the concrete formula: retain aᵢ and take xᵢ = ∑ₖ Bₖᵢ • tₖ. The proof compares the coefficient and element projections. `exists_sections_of_factorizationData` gives, for every concrete datum, a section whose relation, read this way, is the relation the datum factors. The module docstring also lists the converse existence statement `Stacks.Sheaves.RelationSheaf.exists_factorizationData_of_sections`; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FactorizationSheafSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 17 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.RelationSheaf.exists_factorizationData_of_sections`, `Stacks.Sheaves.RelationSheaf.factorizationIota_app_factorizationSheafSectionsEquiv_symm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
