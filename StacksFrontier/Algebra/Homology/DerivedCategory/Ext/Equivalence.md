# Ext groups under equivalences

Module `StacksFrontier.Algebra.Homology.DerivedCategory.Ext.Equivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An equivalence of preadditive categories whose source has binary products is additive by `Functor.additive_of_isEquivalence`. For an additive equivalence F equipped with shift compatibility, `ShiftedHom.mapAddEquiv` identifies Hom(X,Y[n]) with Hom(FX,(FY)[n]); full faithfulness gives a bijection onto Hom(FX,F(Y[n])) and the shift isomorphism gives the target. `ShiftedHom.congrAddEquiv` instead transports both arguments by isomorphisms in one category.

For an additive equivalence of abelian categories with chosen derived categories, `DerivedCategory.Ext.mapAddEquiv` applies this to the induced derived equivalence. `Abelian.zExt.mapAddEquiv` restricts to degree-zero stalks, using compatibility of the induced functor with those stalks; `Abelian.zExt.congrAddEquiv` uses isomorphisms of the two objects. Degrees are arbitrary integers.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/Ext/Equivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
