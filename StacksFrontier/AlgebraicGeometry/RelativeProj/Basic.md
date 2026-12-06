# Graded algebras on the affine site and localization

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`GradedAlgebra` records a nonnegatively graded commutative section ring over each affine open of a scheme, maps from the base functions into degree zero, and functorial graded restrictions, indexed by arbitrary inclusions of affine opens, compatible with those maps; `GradedAlgebra.algebra` is the algebra structure a restriction induces. Quasi-coherence is encoded by localization of the section ring on each principal open at the image of its defining function.

For a graded ring homomorphism ψ : 𝒜 → ℬ that exhibits ℬ as the localization of 𝒜 away from a degree-zero element g, `exists_mem_graded_mul_pow` lifts a homogeneous element after multiplication by a power of the image of g, preserving its degree. A positive-degree element avoiding a target prime therefore has a homogeneous lift whose image also avoids it. So `mapDomain_eq_top_of_isLocalizationAway` shows that the induced morphism Proj ℬ → Proj 𝒜 is defined everywhere (the algebraic half of Tag 01NO), and `GradedAlgebra.mapDomain_res_eq_top` applies this to the restriction along each basic open inclusion D(f) ⊆ U.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
