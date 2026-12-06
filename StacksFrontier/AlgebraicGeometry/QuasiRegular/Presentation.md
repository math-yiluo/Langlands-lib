# Sheaves presented by local polynomials

Module `StacksFrontier.AlgebraicGeometry.QuasiRegular.Presentation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`StalkPresentation X r` on a ringed space `X` consists of a commutative ring `A x` for each point `x` and, for each open `U` containing `x`, a ring map `𝒪_X(U)[T₁, …, T_r] → A x`, compatible with restriction. Every element of `A x` must have a polynomial representative over some neighbourhood of `x`, and a polynomial that maps to zero at `x` must map to zero at every point of some smaller neighbourhood.

`StalkPresentation.Sections` consists of the families in the `A x` that are locally represented by such polynomials. Restriction and gluing are pointwise, which gives the sheaf of rings `StalkPresentation.sheaf`. `StalkPresentation.ofSections` is the map from polynomials over a whole open, while `exists_ofSections` only asserts local representability of a general section. `stalkIso` identifies the stalk at `x` with `A x` by evaluating a germ: the representative property gives surjectivity, and openness of polynomial relations gives injectivity after shrinking.

A `StalkPresentation.Hom` is a family of pointwise ring maps compatible with the polynomial presentations. `StalkPresentation.Hom.sheafMap` acts pointwise and, under the stalk identifications, gives back those maps (`stalkIso_hom_stalkFunctor_map`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiRegular/Presentation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
