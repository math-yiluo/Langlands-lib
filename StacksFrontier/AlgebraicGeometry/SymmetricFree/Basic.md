# Compatible bases of symmetric powers

Module `StacksFrontier.AlgebraicGeometry.SymmetricFree.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a `φ`-semilinear map carries each vector of a basis to its counterpart in another basis, `repr_mapₛₗ` computes its effect on coordinates by applying `φ` to each coefficient. For commutative rings, under the polynomial presentations of the symmetric algebras, `equivMvPolynomial_mapₛₗ` gives the same coefficientwise formula, by agreement on scalars and generators. `basisSymmetricPower_repr_apply` reads the coordinates of an element of `Sym^n` in the monomial basis as coefficients of its polynomial, so the induced map on `Sym^n` also acts on monomial coordinates by `φ` (`repr_symMapₛₗ`) and preserves the corresponding monomial basis vectors (`symMapₛₗ_basisSymmetricPower`).

For a presheaf of modules, `SectionwiseBasis` records a basis with a common index set and restriction maps carrying its vectors to the corresponding vectors. Its coordinate maps form an isomorphism with the free presheaf on the constant presheaf with value that index set (`SectionwiseBasis.isoFreeObj`), and that free presheaf has the standard such basis (`freeObjSectionwiseBasis`). The construction `SectionwiseBasis.symPowInt` supplies, from a sectionwise basis of `Q`, such a basis of the sectionwise symmetric power `PresheafOfModules.symPowInt n Q` in each degree `n : ℕ`, indexed by finitely supported exponent vectors of total degree `n`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SymmetricFree/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SymmetricFree.SectionwiseBasis.repr_restrictₛₗ`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
