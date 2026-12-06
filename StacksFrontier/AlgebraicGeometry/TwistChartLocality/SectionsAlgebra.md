# Algebraic localization maps on standard twist charts

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.SectionsAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ : 𝒜 →+*ᵍ ℬ be a map of ℕ-graded rings and f ∈ A. `awayLocMap` is the induced ring map of ordinary localizations A[1/f] → B[1/ψ(f)], and `awayModuleMap` the corresponding additive map of localized modules, obtained through `localizedAwayEquiv`. Both send x / s to ψ(x) / ψ(s) (`awayLocMap_mk`, `awayModuleMap_mk`, with `localizedAwayEquiv_symm_mk`). The degree-zero ring map `Away.map ψ f` : 𝒜₍f₎ → ℬ₍ψ f₎ is compatible with `awayLocMap` (`val_awayLocMap`), so `awayModuleMap` is semilinear over it (`awayModuleMap_smul_val`).

`awayModuleMap_mem`: `awayModuleMap` carries the degree-zero localization 𝒜(t)₍f₎ of the t-th twist into ℬ(t)₍ψ f₎, for every t ∈ ℤ, checked on the spanning fractions. This gives `twistDegreeZeroMap`, semilinear over `Away.map ψ f` (`twistDegreeZeroMap_smul`), which sends the homogeneous fraction m / fᵏ to ψ(m) / ψ(f)ᵏ (`twistDegreeZeroMap_degreeZeroFraction`).

The module docstring also announces the identification of this map with the comparison on sections of the twisting sheaves; that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/SectionsAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 11 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistChartLocality.image_preimage_basicOpen`, `Stacks.AlgebraicGeometry.TwistChartLocality.mem_basicOpen_map_of_mem_image`, `Stacks.AlgebraicGeometry.TwistChartLocality.twistFibreMap_moduleToFiber`, `Stacks.AlgebraicGeometry.TwistChartLocality.twistPushforwardMap_degreeZeroFraction_val`, `Stacks.AlgebraicGeometry.TwistChartLocality.twistSection_degreeZeroFraction_val`, `Stacks.AlgebraicGeometry.TwistChartLocality.twistSection_degreeZeroToSection_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
