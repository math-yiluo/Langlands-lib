# Rational parameters avoiding finitely many hyperplanes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniRationalMember`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Bertini family D, `linearFormPolynomial` writes a linear functional on the vector space V of the linear system in basis coordinates. `eval_linearFormPolynomial` recovers its value at the vector with those coordinates, and `linearFormPolynomial_ne_zero` uses a nonzero basis coefficient when the functional is nonzero.

Over an infinite base field, `exists_parameterPoint_mem_and_ne_zero` finds a rational parameter in a given nonempty open of the affine parameter space at which finitely many prescribed nonzero linear functionals are all nonzero. The proof takes a nonempty basic open inside the given open; the product of its polynomial with the polynomials of the functionals is nonzero, so over an infinite field it is nonzero at some `k`-point, which then lies in the basic open and avoids the hyperplanes.

For a tuple over the base field itself, `smooth_zeroScheme_of_smooth_specializedDivisor` transfers smoothness of the specialized divisor to smoothness of the zero scheme of the corresponding original section. Base change along the identity is an isomorphism; the specialized section is the pullback by that isomorphism, and the zero scheme commutes with pullback.

The existence of a vector v ∈ V with `Z(ψ(v))` smooth over k and off the hyperplanes, which the module docstring announces, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniRationalMember.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.exists_smooth_zeroScheme_sectionOf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
