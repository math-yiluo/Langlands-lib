# Ext into a derived object and internal Hom cohomology

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomDuality.ExtComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring and `ω` an object of `D(A)` (standard model, modules in universe `max u v`); `ω` need not be dualizing. The file identifies `Hom_{D(A)}(−, ω[i])` with the cohomology `Hⁱ(RHom_A(−, ω))`, as `A`-linear functors.

## Main definitions and results

In the namespace `StacksDraft.DerivedHom.ExtComparison`:

- `derivedHom_map_smul_id_left`: the derived Hom bifunctor of `derivedHomAdjunctionOverRing A` is `A`-linear in its source variable, `RHom(a • 𝟙_K, Ω) = a • 𝟙`. It is proved on K-injective models (`derivedHom_map_smul_id_left_model`, `precomp_smul_id`: precomposition by `a • 𝟙` on a Hom complex is `a • 𝟙`), passing through the scalar equivalence with `ULift A`-modules, and extended to arbitrary objects by conjugating with isomorphisms (`exists_kInjective_scalarLocalization_iso`, `map_op_smul_id_of_iso`, `map_smul_id_of_natIso`, `dualizingDerivedHomFunctor_map_smul_id`).
- `homZeroEquivOverRing`, `homZeroLinearEquivOverRing`: morphisms from the tensor unit into `RHom(K, M)` are morphisms `K ⟶ M`, additively and then `A`-linearly (`homZeroEquivOverRing_naturality_left`, `homZeroEquivOverRing_map_smul`); `homZeroNatIso` is the resulting isomorphism of `ModuleCat A`-valued functors.
- `unitIsoSingle`: the tensor unit is the free module `ULift A` in degree 0.
- `homologyZeroNatIso`: that object corepresents `H⁰` on all of `D(A)` (after a universe lift), via `evalUnitEquiv`, evaluation at `1`.
- `homologyShiftNatIso`: `H⁰(K[i]) ≅ Hⁱ(K)`.
- `extCohomologyComparisonIso`: the composite `Hom(−, ω[i]) ≅ Hⁱ(RHom(−, ω))`, universe-lifted, also using `Dualizing.dualizingDerivedHomShiftIso`.

In the namespace `Dualizing`:

- `extIntoOmegaAtIso`: the restriction to modules placed in degree 0, comparing `extIntoOmegaAt A ω i` with `Hⁱ(RHom(M[0], ω))`.
- `extIntoOmegaAtLinearEquiv`: its component at `M` with the universe lift removed, an `A`-linear equivalence `Hom(M[0], ω[i]) ≃ Hⁱ(RHom(M[0], ω))`.
- `extIntoOmegaAtLinearEquiv_naturality`: compatibility with precomposition by a module map `M ⟶ N`.

The module docstring also lists, as the Ext–cohomology comparison of Stacks Tag 0A7C, an existence statement that the file does not hold; the comparison itself is the definitions above.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomDuality/ExtComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 27 are kept. The 1 left out are not needed by the results for which the extract is made: `Dualizing.nonempty_extIntoOmegaAtIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
