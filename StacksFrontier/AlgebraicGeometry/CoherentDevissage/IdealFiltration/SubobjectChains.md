# Subobject chains and their quotients

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.IdealFiltration.SubobjectChains`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Subobjects in an abelian category C:

- `map_top_eq_kernelSubobject`: in a short exact sequence `X₁ ⟶ X₂ ⟶ X₃`, the image of the top subobject of `X₁` under the first map is the kernel subobject of the second map.
- `cokernelPullbackIso`: for an epimorphism `q : F ⟶ Q` and subobjects B ≤ D of Q, the quotient of the pullbacks of B and D along q is isomorphic to the quotient of D by B. The comparison square is a pullback, so the induced map of cokernels is a monomorphism, and it is an epimorphism because the pullback projection is.
- `subobjectMapObjIso` (in any category): for a monomorphism f, a subobject P and its image under f have isomorphic underlying objects, compatibly with the inclusions (`subobjectMapObjIso_hom_arrow`). Hence `cokernelMapIso`: pushing two subobjects P ≤ Q forward along a monomorphism does not change their quotient.

Finite chains, for any type α: `appendFinSequence f g`, for `f : Fin (m + 1) → α` and `g : Fin (n + 1) → α`, is the chain of length m + n made of all terms of f followed by the terms of g after its first. `appendFinSequence_monotone`: if both chains increase step by step, the last term of f is the first term of g, and n > 0, the concatenation is monotone. The lemmas `appendFinSequence_left`, `appendFinSequence_right`, `appendFinSequence_left_castSucc`, `appendFinSequence_left_succ`, `appendFinSequence_right_castSucc_zero`, `appendFinSequence_right_succ_zero`, `appendFinSequence_right_castSucc` and `appendFinSequence_right_step` give its terms in the first block, at the junction and in the second block.

`coproductFinSuccIso`: in a category with finite coproducts, the coproduct of n + 1 copies of P is isomorphic to the coproduct of n copies of P and one more copy of P.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/SubobjectChains.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
