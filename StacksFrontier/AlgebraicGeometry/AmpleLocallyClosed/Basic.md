# Ample pullback along a compact embedded source

Module `StacksFrontier.AlgebraicGeometry.AmpleLocallyClosed.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `i : X' ⟶ X` be a morphism of schemes with `X` quasi-compact. `compactSpace_and_isEmbedding_iff` reduces the four alternative hypotheses of Tag 0B3E (`i` or `X'` quasi-compact, and `i` an immersion or a topological embedding) to `X'` quasi-compact and `i` a topological embedding: a quasi-compact morphism into a quasi-compact scheme has quasi-compact source (`compactSpace_of_quasiCompact`), and an immersion is a topological embedding.

For an invertible module `L` on `X`, suppose the opens `X_s`, for `s` a global section of a positive tensor power of `L`, form a basis of `X`, and let `φ` be maps from global sections of `L^⊗n` to global sections of `(i^*L)^⊗n` with `X'_{φ s} = i⁻¹(X_s)` (`SectionPullbackCompatible`). Then `isBasisNonvanishing_pullback` gives the same basis property for `i^*L` (`pullbackModule`) when `i` is a topological embedding. `isAmple_modulePullback` proves that `i^*L` is ample when `L` is ample and `i` satisfies one of the four hypotheses, assuming three hypotheses: the basis property for `L`, such a compatible `φ`, and that every `X'_t`, for `t` a global section of a positive power of `i^*L`, contained in an affine open is affine (`IsAffineOfLeAffine`). The proof reduces to `X'` quasi-compact with `i` an embedding, pulls the basis back and upgrades it to a basis of affine opens. The file does not construct `φ`; ampleness is the library's `Stacks.Ample.IsAmple`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleLocallyClosed/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
