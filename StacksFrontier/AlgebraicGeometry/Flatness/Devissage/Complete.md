# Complete geometric dévissage and its distinguished points

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite type and `F` a quasi-coherent `𝒪_X`-module of finite type. A complete dévissage of `F/X/S` over `s ∈ S` is a finite succession of one-step dévissages: at each stage a map `α` from a finite free module on the smooth scheme `Y` to the direct image of the module on the closed subscheme, which becomes an isomorphism after pullback to the residue field of the generic point of the fibre `Y_s`; the next stage dévisses `Coker α` along `Y ⟶ S`, and the last cokernel is zero. The file defines this notion and its pointed form; it proves nothing about them.

## Definitions

- `DevissageStage`: a one-step dévissage with a rank `n`, a map `alpha` from the free module of rank `n`, a generic point of the fibre of `Y ⟶ S` over `s`, and the isomorphism condition there. `DevissageStage.coker` is the cokernel of `alpha`.
- `DevissageChain`: an inductive chain of stages; `last` asks the final cokernel to vanish, `more` follows a stage by a chain for its cokernel.
- `NonemptyCompleteDevissage`: a complete dévissage over `s`, given by such a chain, so with at least one stage (Tag 05HH).
- `PointedDevissageStage`, `PointedDevissageChain`: a stage identified with a one-step dévissage at a given point, with its target point; and a chain whose stages are pointed at `x` and then at the distinguished point of each preceding smooth scheme.
- `NonemptyCompleteDevissageAt`: a nonempty complete dévissage over `f x` with such compatible distinguished points, starting at `x` (Tag 05HI).
- `CompleteDevissageAt`: either the empty dévissage, given a proof that `F` is zero, or a `NonemptyCompleteDevissageAt`.

## Watch for

- `CompleteDevissageAt` is the library's own variant: it admits an empty dévissage of the zero module, which the Stacks definition does not. The Stacks notions are the `Nonempty` versions.
- The quasi-coherence and finite-type facts about each cokernel, and local finite type of `Y ⟶ S`, are stored as data in the chain although they follow from the preceding stage.
- Pointed stages are matched to their one-step dévissages and target points by heterogeneous equality.
- This is the geometric dévissage; the ring-theoretic one of Tag 05HX and Tag 05HZ is a separate notion.
- The module docstring also describes a variant over `s` admitting the empty dévissage, and announces that a complete dévissage at `x` puts `x` in the support of the fibre module and that for a nonzero module a `CompleteDevissageAt` gives a nonempty one. None of these is in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05HH](https://stacks.math.columbia.edu/tag/05HH) | `NonemptyCompleteDevissage` |  |
| [05HI](https://stacks.math.columbia.edu/tag/05HI) | `NonemptyCompleteDevissageAt` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 54 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
