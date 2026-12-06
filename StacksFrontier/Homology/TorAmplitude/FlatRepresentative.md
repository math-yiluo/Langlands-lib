# Termwise tensor products of flat complexes

Module `StacksFrontier.Homology.TorAmplitude.FlatRepresentative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For cochain complexes over a commutative ring R, termwise tensoring with a module detects the flatness of a truncation cokernel and compares bounded-above flat representatives of a derived object.

`tensorRightMixed` tensors with a fixed module of independent carrier universe, and `tensorComplex` applies this functor degreewise. `IsComplexOfFlats` requires flatness of each term. The auxiliary predicate `HasTorAmplitudeIn` requires the cohomology of every termwise tensor to vanish outside [a, b].

`cokernel_flat_of_termwise_torAmplitude` shows that the cokernel of the differential from degree a − 1 to a is flat given termwise flatness and `HasTorAmplitudeIn`. `isZero_homology_tensorComplex_of_acyclic` shows that tensoring a bounded-above acyclic flat complex with any module preserves acyclicity. Consequently, `quasiIso_mapHomologicalComplex_map_of_flat` preserves quasi-isomorphisms between bounded-above flat complexes.

If K is bounded above and termwise flat, and its derived image is isomorphic to that of a flat complex E supported in [a, b], `termwise_torAmplitude_of_flat_representative` yields the termwise condition on K. `cokernel_flat_of_flat_representative` then gives the same flat cokernel.

Tensor exactness in degree a − 1 makes the image inclusion remain injective after tensoring, so a flat quotient criterion applies. For comparison of representatives, descending induction makes the cocycles of a bounded-above acyclic flat complex flat, enabling the mapping cone argument. A bounded-above projective resolution supplies quasi-isomorphisms to both representatives.

The cokernel criterion itself allows unbounded K. Its tests use modules in universe `max u v`, where u is the ring universe and v the universe of the complex. `termwise_torAmplitude_of_flat_representative` and `cokernel_flat_of_flat_representative` require `Small.{v} R` to construct the projective resolution and use the standard derived category; `quasiIso_mapHomologicalComplex_map_of_flat` needs no such hypothesis. The module docstring lists `BoundedAbove` among the file's definitions; it is defined in `StacksFrontier.Homology.TorAmplitude.Defs`.

Tag 0653 concerns the flat-cokernel conclusion, and Tag 00M5 is cited for the flat quotient criterion; places in EGA and SGA are in the table below.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 2.1.10 | `isZero_homology_tensorComplex_of_acyclic` | special case |
| SGA | 4 V 1.2 | `isZero_homology_tensorComplex_of_acyclic` | special case |
| EGA | 0 11.9.3 | `quasiIso_mapHomologicalComplex_map_of_flat` | (i), special case |
| EGA | III 6.10.3 | `quasiIso_mapHomologicalComplex_map_of_flat` | Remark 6.10.3(ii) |
| SGA | 4 XVII 4.1.9 | `termwise_torAmplitude_of_flat_representative` | special case |
| SGA | 6 I 5.1 | `termwise_torAmplitude_of_flat_representative` | (i) ⇒ (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/FlatRepresentative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
