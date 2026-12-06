# Ample pullback and the basic-open refinement condition

Module `StacksFrontier.AlgebraicGeometry.AmplePullback.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `i : X' ⟶ X` and an invertible `L` on `X`, `powNonvanishingOpen_pullbackPowSection` identifies, as opens, the nonvanishing locus of the pulled-back section `i^*s` of a power of `i^*L` with `i⁻¹(X_s)` (Tag 0H78). So, for `L` ample, every point of `X'` lies in such a pullback of an affine `X_s`, whatever `i` is (`exists_mem_powNonvanishingOpen_pullbackPowSection`). If `i` is affine, these preimages of affine opens are affine, and `X'` is quasi-compact because `i` and `X` are; this proves `isAmple_modulePullback_of_isAffineHom`, and `isAmple_modulePullback_of_isClosedImmersion` is the case of a closed immersion. Both are unconditional.

`BasicOpenIsPowNonvanishing X L` asks that every basic open `D(g)`, for `g` a section of `𝒪_X` over an affine `X_s` with `s` a section of a positive power of `L`, be `X_t` for some global section `t` of a positive power of `L`. Under this premise ampleness implies that the opens `X_s` form a basis (`isBasisNonvanishing_of_isAmple`): refine an affine `X_s` through the point by a basic open inside the prescribed neighbourhood. `isAmple_modulePullback` then proves Tag 0B3E in the shape of its statement: `i^*L` is ample when `L` is ample and `i` is an immersion or a topological embedding, with `i` or `X'` quasi-compact, given the premise for `L`. `amplePullbackGap_of_basicOpenIsPowNonvanishing` derives the library's `Stacks.RelativeVeryAmple.AmplePullbackGap` from the premise for every ample invertible module on every scheme.

The premise stands for a consequence of Tag 01PW and is not proved here. The module docstring also announces the case of an affine `X'` and a relative-ampleness consequence; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmplePullback/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 9 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AmplePullback.isAmple_modulePullback_of_isAffine`, `Stacks.AmplePullback.isRelativelyAmple_of_hasRelativeTwistImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
