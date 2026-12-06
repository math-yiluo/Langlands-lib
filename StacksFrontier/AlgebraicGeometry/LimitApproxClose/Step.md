# Assembling a relative approximation from overlap charts

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.Step`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let S be a scheme with opens V and Y, V ⊔ Y = ⊤ and Y affine. Let pv be a limiting cone with vertex V over a diagram Dv, indexed by the order dual of a nonempty directed preorder K, with affine transitions and stages locally of finite type and quasi-compact over the terminal scheme. Let W be a family of quasi-compact opens of the stages, compatible by inverse image, each pulled back by pv to V ⊓ Y.

In `Stacks.GluedStep`, `mdl` is the diagram of the opens W; `cw` is the cone over it with vertex V ⊓ Y; `sec` and `tau` are its rings of sections and their cocone; `str` is the restriction Γ(Y) → Γ(V ⊓ Y); `rng` is the fibre product of Γ(Y) and Γ(W k) over Γ(V ⊓ Y), with cocone `rngCocone` to Γ(Y). `chart` maps each model into the spectrum of its fibre product, compatibly with the transitions (`chart_naturality`). Given g : Fin n → Γ(Y) and sections f k l of the models restricting to the same sections of V ⊓ Y, `fam` is the family of pairs, `idx` the preorder of pairs of a stage and a subalgebra charted by it, `legOpen` and `legSpec` the two legs of the gluing over it, and `coneX`, `coneWp`, `coneY` the three cones; `keyY` gives the agreement of the legs on the overlap.

`approximation_of_data` gives a finite-type approximation of S relative to pv, with cofinal index map, assuming that the stages of Dv are quasi-compact, that the index is nonempty and directed, the components of `legSpec` are open immersions, the spectra are of finite type, both legs satisfy the inverse-image condition, the cones satisfy the image and compatibility conditions and are limiting, and the projection is cofinal. Its ambient system glues the two legs stagewise.

`exists_approximation` gives the same conclusion assuming that the cone `cw` is limiting and its cocone of sections colimiting, that the standard opens of g in Y lie in the overlap and cover it, and that the f are compatible with the transitions with affine standard opens covering each model. It derives the hypotheses above: the image of each chart is the union of the standard opens of the family, the localizations are of finite type, the index is directed with cofinal projection, the subalgebras have colimit Γ(Y), so that Y is the limit of their spectra, and the other two cones stay limiting under cofinal reindexing.

`Scheme.FiniteTypeApproximation.ofWhisker` turns an approximation over a system reindexed along a monotone map into one over the original. All preorders, rings and schemes share one universe. The glued approximation is only asserted to exist; the definition the module docstring names for it is absent.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/Step.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
