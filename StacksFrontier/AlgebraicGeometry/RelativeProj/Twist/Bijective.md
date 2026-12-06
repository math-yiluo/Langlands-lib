# Sections of twists under degreewise localization in degree zero

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Bijective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let φ : 𝒜 → ℬ be a graded map of nonnegatively graded commutative rings with ℬ₊ ⊆ φ(𝒜₊)ℬ, so that `Proj.map φ` : Proj ℬ → Proj 𝒜 exists, and assume `IsAwayDegreewise` for φ away from g ∈ 𝒜₀. Since `Proj.map φ` is an open immersion with image D₊(g), the comparison of homogeneous primes is injective (`injective_comapFun`), open (`isOpenMap_comapFun`), and has every point of D₊(g) in its image (`exists_comapFun_eq`).

For any open W of Proj 𝒜 on which g does not vanish and any n ∈ ℤ, `bijective_sectionsMap` shows that the comparison `sectionsMap` of degree-n fraction families, from W to its inverse image in Proj ℬ, is a bijection. For injectivity (`injective_sectionsMap`), equality of images is checked at the point over each point of W and transferred along the injective local ring map. For surjectivity (`surjective_sectionsMap`), the local-ring bijections lift the values pointwise (`exists_fibre_localRingHom_eq`). Local homogeneous fraction representatives lift after multiplying numerator and denominator by a common power of φ(g), which does not change their degrees (`exists_lift_integerGrading`, `localRingHom_mk_eq`); openness of the point comparison (`imageOpens`) then shows the lifted family is locally a fraction of degree n (`locallyModuleFraction_of_localRingHom_eq`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Bijective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
