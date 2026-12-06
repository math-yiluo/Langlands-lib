# Successor compatibility for comparisons of equivalence iterates

Module `StacksFrontier.CategoryTheory.Equivalence.PowIntertwinerSucc`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `e, e′` be autoequivalences on categories `A, B`, let `R : A ⥤ B` be a functor, and take pointwise isomorphisms `α_M : R(eM) ≅ e′(RM)`. The theorem `powNatIntertwineObj_succIso` says that, for natural-number degrees `n`, applying R to the successor isomorphism for e and then comparing at degree `n + 1` agrees with first applying `α` at `e^nM`, then e′ of the degree-n comparison and the successor for e′.

`powNatIntertwineObj_inverseSuccIso` proves the corresponding identity for removing one inverse iterate, using the transported comparison of the quasi-inverses and the counit. The recursive proof uses naturality of the successor isomorphisms, with the negative boundary case given by counit naturality. `powIntertwineObj_succIso` combines the cases for every integer degree, including `−1` to 0. The given `α` is only an objectwise family of isomorphisms; no naturality of `α` is assumed.

The module docstring also announces a compatibility of the comparison with the maps induced by a natural transformation `e.functor ⟶ 𝟭`; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Equivalence/PowIntertwinerSucc.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Equivalence.powIntertwineObj_incl`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
