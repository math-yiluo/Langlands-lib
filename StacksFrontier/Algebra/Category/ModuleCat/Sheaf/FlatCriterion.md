# Local factorization of a relation in a flat sheaf of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of commutative rings on (C,J) and F a flat sheaf of O-modules (the library's `Stacks.SheafOfModules.IsFlat`). For every relation Σᵢ aᵢsᵢ = 0 among sections over U, `Stacks.SheafOfModules.hasLocalSingleRelationFactorizations_of_isFlat` gives a covering sieve of U on which the sections factor through a finite free module: on each arrow V ⟶ U there are sections tₖ and coefficients Bₖᵢ with sᵢ|V = Σₖ Bₖᵢ tₖ and Σᵢ Bₖᵢ (aᵢ|V) = 0 for every k.

The lemma `isLocallyInjective_tensorRight_map_of_isFlat` shows that tensoring with the underlying presheaf of F preserves local injectivity. It compares the tensor maps before and after sheafification via the unit, using flatness on the sheafified map. The element `relElt` associated to the relation lies in the tensor product of the relation subpresheaf with F and dies in the tensor product with the ambient free presheaf (`tensorRight_map_ι_relElt`). It therefore vanishes locally, and the algebraic factorization lemma `Stacks.SheafOfModules.exists_relFactorization` of another file, applied there, gives the matrix and sections.

This is the implication from flatness to a single local relation factorization (Stacks Tag 08FC). Ring and module values are in universe max(v,w), where v is the arrow universe, with sheafification of abelian presheaves, the local-bijectivity characterization, and preservation of sheaves by forgetting commutativity of rings.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
