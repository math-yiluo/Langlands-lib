# From pointed geometric to pointed algebraic dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.AlgebraTranslationAt`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite type between affine schemes, `F` a quasi-coherent `𝒪_X`-module of finite type, and `x : X` with prime `q` of `Γ(X, ⊤)`. The file turns a complete dévissage of `F/X/S` at `x` (Stacks 05HI) into one of the `Γ(X, ⊤)`-module `Γ(F, ⊤)` over `Γ(S, ⊤)` at `q` (Stacks 05HZ), the algebra structure being induced by `f`.

- `AlgebraicGeometry.PointedDevissageStage.exists_toPointed`: for a stage over `s = f x` pointed above `x`, and `r` the prime of `s`, the algebraic stage that `toDevissageStage` builds from the stage's `sectionsAlpha` has pointed data whose lower prime is the prime of the stage's distinguished point of `Y` and whose upper prime contracts along `i` to `q`. The proof resolves the heterogeneous equalities of the pointed stage and takes the fields from the pointed dictionary of one-step dévissages at a point.
- `AlgebraicGeometry.PointedDevissageChain.toPointedCompleteDevissage`: by structural recursion on a pointed chain, a `Module.PointedCompleteDevissage` over `r`, pointed at `q`. A final stage gives a one-stage dévissage, surjective because its cokernel vanishes; a nonfinal stage is prepended to the translation of the tail, taken at the lower prime, the sections of the sheaf cokernel being identified with the algebraic cokernel.
- `Module.nonempty_completeDevissageAt_of_nonemptyCompleteDevissageAt`: a `NonemptyCompleteDevissageAt` at `x` gives a `Module.NonemptyCompleteDevissageAt` at `q`, with base prime that of `f x`.
- `Module.nonempty_completeDevissageAt_of_completeDevissageAt` (Stacks 05I0 (2)): the same for `CompleteDevissageAt`; the empty dévissage of a zero module goes to the empty algebraic one, since the global sections of a zero sheaf are trivial.

## Watch for

- Only this direction of Stacks 05I0 (2) is in the file; the converse cited in the docstrings is in another file.
- The statement is about the rings of global sections, not about rings `A`, `B` and a module `N` with `X = Spec B`.
- The module docstring also lists a lemma on modules whose associated sheaf is zero and a closed-point lemma for pointed stages; neither is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05I0](https://stacks.math.columbia.edu/tag/05I0) | `nonempty_completeDevissageAt_of_completeDevissageAt` | (2): a geometric complete dévissage at a point gives an algebraic one |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraTranslationAt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.PointedDevissageStage.exists_closedPoint`, `AlgebraicGeometry.subsingleton_of_isZero_tilde`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
