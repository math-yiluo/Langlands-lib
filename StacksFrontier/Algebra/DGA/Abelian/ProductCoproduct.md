# Coordinate constructions of products and coproducts of DG modules

Module `StacksFrontier.Algebra.DGA.Abelian.ProductCoproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a family of right differential graded modules over one differential graded algebra over a commutative ring, with the index type in the carrier universe.

## Main definitions and results

- For each degree n, `prodPn` is the submodule of the ordinary Cartesian product in which every coordinate belongs to the n-th piece. The carrier `prodSub` of the product object is the sum of these simultaneous homogeneous pieces, rather than the whole unrestricted product. The pieces are independent because each coordinate has a direct sum grading (`prodPn_indep`). The coordinatewise action and differential `prodD0` preserve the graded sum, giving the object `prodObj`, projections `prodπ` and lift `prodLift`.
- For the coproduct, `coprodPn` further requires finite support in the family index. Its graded sum `coprodSub` gives `coprodObj`, with single-coordinate inclusions `coprodι`. Every element has finite coordinate support, and `coprodSub_repr` expresses it as a sum of its inclusions over any finite set containing that support.
- Given a map from each family member to a fixed target, `coprodDesc` sums their values on the finitely many nonzero coordinates. The sum does not depend on the finite set containing the support, since the extra terms are zero (`coprodGenSum_subset`, `coprodDescent0_eq_genSum`); compatibility with the right action, the grading and the differentials is checked on such a sum over a common finite set. `coprodDescent0_incl` says that the underlying map `coprodDescent0` of `coprodDesc`, composed with the i-th inclusion, is the underlying map of the i-th given one.

The file states no universal property; that these objects are products and coproducts in the category of right differential graded modules is proved in `StacksFrontier.Algebra.DGA.Abelian.AbelianComplete`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/Abelian/ProductCoproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 62 declarations of the source file 60 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.mem_coprodSub`, `DifferentialGradedModule.mem_prodSub`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
