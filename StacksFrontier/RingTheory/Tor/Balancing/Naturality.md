# Bifunctorial balancing and symmetry of Tor

Module `StacksFrontier.RingTheory.Tor.Balancing.Naturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, the comparison between the two derived tensor products is natural in both modules. This file establishes naturality in the first variable for the comparison already constructed with that variable fixed.

- `Tor_iso_Tor'.overMap` lifts a module map f to a map between the chosen projective surjections. `Tor_iso_Tor'.syzygyMap` restricts this lift to the kernels. `Tor_iso_Tor'.hsbHom` then lifts the morphism of syzygy sequences to a morphism of the horseshoe short exact sequences of complexes.
- `Tor_iso_Tor'.naturality` proves that the comparison `Tor_iso_Tor'.app` commutes with the maps induced by f in every degree. `Tor_iso_Tor'` packages this as an isomorphism of bifunctors between deriving tensor product in the second variable and deriving it in the first.
- `tor_symm_canonically_iso` proves existence of a natural isomorphism between degree-i Tor and degree-i Tor with the two arguments exchanged, for every natural number i. Its witness composes the balancing isomorphism with the inverse of the comparison induced by tensor symmetry.

The horseshoe morphism extends the lifts on the two outer resolutions by recursively lifting an off-diagonal correction in the middle. Naturality in degree zero comes from the tensor product identifications, and in degree one from the maps on the common kernel. For higher degrees, naturality of the connecting maps makes both dimension shifts compatible with the syzygy map.

The isomorphisms concern modules in the universe of R. In the induction step `Tor_iso_Tor'.naturality_succ`, `ih` is naturality one degree lower for the map of syzygies. The full naturality theorem proves this recursively.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00M3](https://stacks.math.columbia.edu/tag/00M3) | `tor_symm_canonically_iso` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.6.5 | `Tor_iso_Tor'` | (iii) |
| EGA | III 6.3.4 | `Tor_iso_Tor'` | special case |
| EGA | III 6.3.5 | `tor_symm_canonically_iso` | (i), special case |
| EGA | III 6.5.5 | `tor_symm_canonically_iso` | S = X = Y = Spec R |
| EGA | III 6.7.13 | `tor_symm_canonically_iso` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Tor/Balancing/Naturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
