# Geometrically integral affine fibres and base change

Module `StacksFrontier.RingTheory.Flat.GeometricFibresStage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative A-algebra C, `Algebra.geometricallyIntegralFibreLocus A C` is the set of primes p of A such that C ⊗[A] K is a domain for every field K over A with ker(A → K) = p. `Algebra.geometricallyIntegral_iff_forall_isDomain_tensorProduct` shows that Mathlib's `AlgebraicGeometry.GeometricallyIntegral` for Spec C → Spec A is the condition that C ⊗[A] K is a domain for every field K over A, and `Algebra.geometricallyIntegral_iff_forall_mem_geometricallyIntegralFibreLocus` restates it as membership of every prime in the locus.

`Algebra.nontrivial_tensorProduct_of_mem_rangeComap`: for an A-algebra R and a field K over A, R ⊗[A] K is nonzero when ker(A → K) lies in the image of Spec R → Spec A. Let S = R ⊗[A] S₀ be a pushout such that S ⊗[R] L is a domain for every field L over R. `Algebra.isDomain_tensorProduct_of_nontrivial` shows that S₀ ⊗[A] K is a domain whenever R ⊗[A] K is nonzero: a residue field L of R ⊗[A] K is an extension of K over R, and K ⊗[A] S₀ injects into L ⊗[K] (K ⊗[A] S₀) ≅ S₀ ⊗[A] L, a domain. Hence `Algebra.mem_geometricallyIntegralFibreLocus_of_mem_rangeComap` puts every prime in the image of Spec R → Spec A in the locus of S₀. Conversely `Algebra.mem_geometricallyIntegralFibreLocus_of_isPushout` carries membership of a contracted prime up to the base change C′ = A′ ⊗[A] C. All rings and test fields lie in one universe. See [Stacks 05FT](https://stacks.math.columbia.edu/tag/05FT), [05FH](https://stacks.math.columbia.edu/tag/05FH) and [05FG](https://stacks.math.columbia.edu/tag/05FG).

The module docstring also announces descent along a map surjective on spectra and a geometrically integral stage of a finite type system; the file does not hold them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/GeometricFibresStage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Algebra.FiniteTypeSystem.exists_geometricallyIntegral_stage`, `Algebra.geometricallyIntegral_of_comap_surjective`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
