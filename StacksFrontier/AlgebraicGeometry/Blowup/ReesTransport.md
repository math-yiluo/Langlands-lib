# Transport of Rees algebras between coefficient rings

Module `StacksFrontier.AlgebraicGeometry.Blowup.ReesTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map `φ : R → S` and ideals `I, J` with `Ideal.map φ I = J`, `reesAlgebraHom` transports the Rees algebra by applying `φ` to polynomial coefficients. The map lands in the Rees algebra of `J` because coefficients of degree `n` in `Iⁿ` map into `Jⁿ`. `reesGradedHom` records the same map as a graded ring homomorphism, since applying `φ` keeps the vanishing coefficients of a homogeneous element zero.

The composition identity `reesGradedHom_comp` and the surjectivity result `surjective_reesGradedHom` use a map `ψ` back carrying `J` onto `I`: a left inverse gives identity on composition, and a right inverse makes the forward transport surjective. With both inverse identities, `isIso_map_reesGradedHom` gives an isomorphism on Proj. Surjectivity supplies the needed condition on the irrelevant ideals.

On degree zero the transport is just the original map `φ`, by `gradedZeroRingHom_reesGradedHom`. With the irrelevant-ideal condition, `map_reesGradedHom_comp_toSpec` therefore identifies the map on Proj as a morphism over the corresponding map on spectra. This is transport along a coefficient map with explicit conditions, not arbitrary base change of blowups.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/ReesTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
