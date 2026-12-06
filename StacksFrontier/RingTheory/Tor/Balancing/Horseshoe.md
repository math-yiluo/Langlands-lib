# The horseshoe resolution and dimension shifting for Tor

Module `StacksFrontier.RingTheory.Tor.Balancing.Horseshoe`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring R, let P₀ → M be the chosen projective surjection and K its kernel. The file resolves the resulting syzygy sequence and uses it to compare the two ways of deriving tensor product, denoted `Tor` in the second variable and `Tor'` in the first.

- `Tor_iso_Tor'.Horseshoe` packages projective resolutions lifting K → P₀ → M, with compatible augmentations and a splitting of the sequence in each degree. `Tor_iso_Tor'.horseshoe` constructs this package using the biproducts of the chosen K and M resolutions in the middle. `Tor_iso_Tor'.tor'LES_ses` shows that tensoring these complexes on the right with any N still gives a short exact sequence.
- `Tor_iso_Tor'.oneIso_tor'Ker` identifies degree-one `Tor'` for fixed M with the functor sending N to the kernel of K ⊗ N → P₀ ⊗ N. `Tor_iso_Tor'.oneIso` compares degree-one `Tor` and `Tor'` through that kernel functor.
- `Tor_iso_Tor'.tor'Shift` identifies degree j + 2 for M with degree j + 1 for K on the `Tor'` side for every j ≥ 0. `Tor_iso_Tor'.app` uses the degree-zero and degree-one comparisons and recursively applies the shifts on both sides to give the comparison in every degree.

The middle differential has an off-diagonal map constructed inductively by projective lifting. The outer augmentations are quasi-isomorphisms, so the homology exact sequences give the same for the middle augmentation. After tensoring, projectivity of P₀ gives vanishing of the middle homology in positive degrees. The connecting maps then give the kernel description and the shift, naturally in N.

The comparison `Tor_iso_Tor'.app` fixes M and is a natural isomorphism in N. The modules lie in the universe of R.

## References

Weibel, 2.2.8, for the horseshoe lemma.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 11.2.3 | `Tor_iso_Tor'.oneIso_tor'Ker_comp` | Tor₁(M, special case |
| EGA | IV 11.2.3 | `Tor_iso_Tor'.oneIso_tor'Ker` | Tor₁(M, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Tor/Balancing/Horseshoe.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
