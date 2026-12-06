# Fibre algebra and quotient lemmas for geometric integrality

Module `StacksFrontier.RingTheory.Flat.ProjectiveOfIntegralFibresQuotient`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

This file develops the fibre and quotient lemmas for the Noetherian induction that proves projectivity of a flat finite-type algebra with geometrically integral fibres.

## Fibre lemmas

- `AlgebraicGeometry.geometricallyIntegral_algebraMap_iff_residueField` identifies geometric integrality of Spec(S) → Spec(R) with geometric integrality of S ⊗ κ(𝔭) over κ(𝔭) for every prime 𝔭 of R. `AlgebraicGeometry.GeometricallyIntegral.baseChange_algebraMap` shows this property survives extension to any commutative R-algebra A. For such S, `AlgebraicGeometry.GeometricallyIntegral.isDomain_tensorProduct` and `AlgebraicGeometry.GeometricallyIntegral.nontrivial_tensorProduct` say that S ⊗ K is a domain, hence nonzero, for every field K over R, and `AlgebraicGeometry.GeometricallyIntegral.map_maximal_ne_top` that 𝔪S ≠ S for every maximal ideal 𝔪 of R.
- `associatedPrimes.eq_singleton_ker` identifies the sole associated prime of a domain N that is an S-algebra, viewed as an S-module, with the kernel of S → N. For a flat A-algebra C, `Algebra.ker_algebraMap_tensorProduct_residueField` computes this fibre-map kernel at 𝔭 as 𝔭C.
- `AlgebraicGeometry.GeometricallyIntegral.map_sup_ne_top` says that for a flat A-algebra C with geometrically integral fibres, IC + 𝔮 is proper if I lies in the Jacobson radical of A and 𝔮 is an associated prime of the fibre over its contraction. The proof identifies 𝔮 with 𝔭C and puts IC + 𝔭C inside the extension of a maximal ideal, whose fibre is nonzero.

The fibre lemmas use the field-valued test for geometric integrality and tensor cancellation. A field-valued point factors through the residue field at the kernel of its structure map.

## Quotient lemmas

`TensorProduct.quotTensorEquivQuotSMulBase` identifies the base change of M from A to A/J with M/JM by an A/J-linear isomorphism. `Module.Flat.projective_of_projective_tensorProduct_quotient_nilradical` lifts projectivity of a flat module from its base change to A modulo the nilradical when A is Noetherian. The lift uses nilpotence of the nilradical and the projectivity criterion for nilpotent ideals. `Module.Projective.of_subsingleton` records that a zero module is projective, and `RingHom.ker_lt_ker_of_tower` proves strict growth of the kernel in a compatible tower R → A → D when the first map is surjective and the second has nonzero kernel.

The geometric integrality statements use Mathlib's morphism property and take the rings and test fields in one universe. The projectivity lemma is the step of the induction that passes from the reduced quotient to the original ring. It takes projectivity of the base change as the induction input `h`.

## References

Stacks Project, Tag 05FS for the induction, Tag 05DP for the associated-prime hypothesis, Tag 05CG for the nilpotent lifting step, and Tag 05DX.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/ProjectiveOfIntegralFibresQuotient.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
