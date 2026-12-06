# Homeomorphism of fibres from a homeomorphism on total spaces

Module `StacksFrontier.AlgebraicGeometry.FibreDimension.IntegralReduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ S and f' : X' ⟶ S' be morphisms of schemes, eρ : X' ≃ₜ X a homeomorphism of the underlying spaces and σ : S' ⟶ S a morphism injective on points, with f(eρ x') = σ(f' x') for every x'. For a point s' of S', `fiberHomeoOfSquare` gives a homeomorphism between the scheme-theoretic fibre of f' over s' and the fibre of f over σ s'. Each scheme-theoretic fibre is identified topologically with the corresponding set-theoretic fibre, and injectivity of σ makes eρ carry the one exactly onto the other.

The reduction morphisms, the morphism of reductions and the reduction of Tag 053R to integral schemes announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FibreDimension/IntegralReduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 1 are kept. The 24 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
