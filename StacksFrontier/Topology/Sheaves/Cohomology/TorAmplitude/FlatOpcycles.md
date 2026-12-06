# Flat cycles and opcycles at the bottom of a bounded flat complex

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.FlatOpcycles`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules lie in one universe, with a derived category D(𝒪_X) of any hom universe. Let P be a complex of flat 𝒪_X-modules concentrated in degrees [n, b] (`P.IsStrictlyGE n`, `P.IsStrictlyLE b`) whose canonical truncation τ_{≥ n+1}P has Tor amplitude in [n + 1, b].

## Main results

- `isFlat_cycles_of_hasTorAmplitude_truncGE`: the cycles Zⁿ(P) = Ker(Pⁿ → Pⁿ⁺¹) are flat.
- `isFlat_opcycles_of_hasTorAmplitude_truncGE`: the opcycles in degree n + 1, that is Coker(Pⁿ → Pⁿ⁺¹), are flat.
- `isFlat_homology_of_hasTorAmplitude_of_isLE`: if E ∈ D(𝒪_X) has no cohomology above n (`E.IsLE n`) and Tor amplitude in [n, b], then Hⁿ(E) is flat.
- `hasTorAmplitude_obj₁` (Tag 08CJ (3)): in a distinguished triangle K → L → M → K[1], if L has Tor amplitude in [a + 1, b + 1] and M in [a, b], then K has Tor amplitude in [a + 1, b + 1]. It is the abstract statement `TorAmplitude.hasTorAmplitude_obj₁` applied to `tensorSingleFunctor X F`, the derived tensor product with F[0] as an endofunctor of D(𝒪_X).
- `hasTorAmplitude_mono` (a larger interval) and `hasTorAmplitude_of_iso` (isomorphic objects) are formal properties of `HasTorAmplitude`; `isFlat_of_isZero` says that a zero module is flat.

## Proofs

For Hⁿ(E), Tag 08CI represents E by a complex K of flat modules concentrated in [n, max(b, n)]. Its cohomology vanishes above n, so the sequences 0 → Zⁱ(K) → Kⁱ → Zⁱ⁺¹(K) → 0 are short exact for i ≥ n, and flatness descends from the vanishing cycles above the top degree to Zⁿ(K) ≅ Hⁿ(E) (Tag 03EY (2)).

For the cycles, P has Tor amplitude in [n, b + 1] by the easy direction of Tag 08CI, and the truncation triangle τ_{≤ n}P → P → τ_{≥ n+1}P → (τ_{≤ n}P)[1] with Tag 08CJ (3) gives τ_{≤ n}P Tor amplitude in [n, b + 1]. That complex sits in degree n with cohomology Zⁿ(P), and the previous result applies.

For the opcycles, the flat-cokernel criterion of Tag 08CH, `FlatCokernel.isFlat_cokernel_of_hasTorAmplitude`, is applied to the cone of τ_{≤ n}P → P. Its terms are Zⁿ(P) in degree n − 1 and Pᵐ in every other degree, so it is a bounded complex of flat modules; in D(𝒪_X) it is isomorphic to τ_{≥ n+1}P; and in degrees n and n + 1 it agrees with P, so the differentials out of degree n have isomorphic cokernels.

## Watch for

The module docstring also announces that a module whose Tor amplitude starts at its own degree is flat; the file does not hold that statement. The two main results are the steps of the proof of Tag 08CP that make Ker(d^{a-1}) and Coker(d^{a-1}) flat, with a = n + 1.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatOpcycles.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 11 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.TorAmplitude.FlatOpcycles.isFlat_of_hasTorAmplitude_single`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
