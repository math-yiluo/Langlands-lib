# Localized fibers and clearing denominators for twists

Module `StacksFrontier.AlgebraicGeometry.TwistBaseChange.Fibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let ψ : 𝒜 →+*ᵍ ℬ be a map of ℕ-graded rings A → B.

- `bijective_fibreMap`: if ψ is the algebra map of a localization B = A[1/g] (for any g), the comparison `fibreMap` on the fibres at homogeneous primes x, y with x = ψ⁻¹(y) is bijective, with no further hypothesis on the primes; both localizations at the prime are identified.
- `notMem_base_of_notMem`: for a point y of the domain of the induced morphism of Proj, a homogeneous c ∈ A with ψ(c) outside the prime of y lies outside the prime of its image point.

Now let B = A[1/g] with g ∈ 𝒜 0.

- `exists_mem_twistGrading_mul_pow`: an element b of the degree-i piece of the n-th twist of ℬ satisfies b · ψ(g)ᵏ = ψ(β) for some β in the degree-i piece of the n-th twist of 𝒜 (the same i).
- `mul_mem_twistGrading`: multiplication by a degree-zero element preserves each twisted piece.
- `exists_fraction_lift`: for b in the degree-K piece of the n-th twist of ℬ and s ∈ ℬ K, there are β in the degree-K piece of the n-th twist of 𝒜, c ∈ 𝒜 K and m with ψ(c) = s · ψ(g)ᵐ and s · ψ(β) = ψ(c) · b. It clears denominators in numerator and denominator by the previous two lemmas.

The module docstring also announces a bijectivity statement for the twists, the open immersion onto D₊(g) and its image; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistBaseChange/Fibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 7 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistBaseChange.bijective_twistFibreMap`, `Stacks.AlgebraicGeometry.TwistBaseChange.isOpenImmersion_mapHom`, `Stacks.AlgebraicGeometry.TwistBaseChange.notMem_of_isUnit_mul`, `Stacks.AlgebraicGeometry.TwistBaseChange.opensRange_mapHom`, `Stacks.AlgebraicGeometry.TwistBaseChange.range_mapHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
