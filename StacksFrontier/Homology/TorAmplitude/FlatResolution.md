# Bounded flat representatives in the derived category

Module `StacksFrontier.Homology.TorAmplitude.FlatResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, Tor amplitude in an interval is equivalent to having a flat cochain representative whose terms are concentrated in that interval. For modules, finite Tor dimension can also be expressed using a roof of complexes.

`HasFlatRepresentative` means that the derived object is isomorphic to the localization of a complex E of flat modules with zero terms outside [a, b]. `isZero_homology_of_hasTorAmplitude` shows that if the localization of K has amplitude in [a, b], then the cohomology of K vanishes outside [a, b]. `hasTorAmplitude_iff_hasFlatRepresentative` proves the equivalence for any derived object.

`moduleHasFiniteTorDimension_iff_exists_flat_roof` characterizes finite Tor dimension of M by the existence of a bounded complex E of flat modules and a roof of quasi-isomorphisms E → C ← M[0], where M[0] is the complex concentrated in degree zero.

Testing with R gives the cohomology bound. Choose a termwise projective representative vanishing above b and use the termwise amplitude criterion to show that its cokernel in degree a is flat. Canonical truncation below a gives the required representative. Conversely, termwise tensors of such a representative already vanish outside the interval. The roof criterion uses the characterization of derived isomorphisms by roofs.

The derived-category model is an instance parameter. The amplitude theorems quantify over modules in the ring universe and take a tensor bifunctor as input. The hypotheses `comparison` and `isLeftDerived` supply the comparison with ordinary tensoring and certify that each slice at a module in degree zero is a left derived functor.

Tag 0654 is cited for the flat representative criterion. The truncation comparison above degree a is a special case of a clause of SGA 4 XVII 1.1.13.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.13 | `isIso_πTruncGE_f` | clause, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/FlatResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
