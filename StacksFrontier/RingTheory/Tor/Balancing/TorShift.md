# Low-degree Tor and dimension shifting

Module `StacksFrontier.RingTheory.Tor.Balancing.TorShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file develops the first-variable homology sequence for Tor over a commutative ring R. Its convention is that `Tor` derives M ⊗ − in the second variable, while `Tor'` derives − ⊗ N in the first. The modules are in the universe of R.

- `tensorLeft_preservesFiniteColimits` and `tensorRight_preservesFiniteColimits` express right exactness of tensoring on either side. `tensorRight_preservesFiniteLimits` supplies left exactness when the fixed module is flat. `torFlip_iso_Tor'` lifts the tensor braiding through left derivation to identify the swap of `Tor` with `Tor'` in every degree.
- `Tor_iso_Tor'.zeroIso` compares the degree-zero functors for fixed M via the tensor product. `Tor_iso_Tor'.syzygy` is the kernel K of the chosen projective surjection P₀ → M. `Tor_iso_Tor'.oneKer` sends N to the kernel of K ⊗ N → P₀ ⊗ N, and `Tor_iso_Tor'.oneIso_torKer` identifies degree-one `Tor` for M with this functor, naturally in N.
- `lesShift.ses` tensors a short exact sequence in the first variable with a projective resolution of N to get a short exact sequence of complexes. `Tor_iso_Tor'.tor_flat_isZero` shows that higher Tor vanishes when the first module is flat.
- `Tor_iso_Tor'.lesShift00M3` gives the shift from degree n + 2 on the last term to degree n + 1 on the first term, for a short exact sequence with flat middle term. It is natural in N, and `lesShift.comp_naturality_S` proves compatibility with morphisms of such sequences. `Tor_iso_Tor'.torShift` applies the shift to K → P₀ → M.

Right exactness gives the degree-zero identifications. For the shift, vanishing of both flanking middle homology groups makes the connecting map an isomorphism. In degree one the connecting map instead identifies Tor with a kernel that can be a proper submodule of K ⊗ N.

## References

Stacks Tag 00M4 is cited for the sign in the symmetry comparison.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 4.1.5 | `(anonymous instance)` | special case |
| SGA | 4 IV 12.9 | `(anonymous instance)` | special case |
| SGA | 5 V 1.2.1 | `(anonymous instance)` | Module case |
| EGA | 0 4.1.5 | `(anonymous instance)` | special case |
| EGA | III 7.2.5 | `(anonymous instance)` | (c) ⇒ (a) |
| EGA | III 7.2.6 | `(anonymous instance)` | special case |
| SGA | 4 IV 12.9 | `(anonymous instance)` | special case |
| SGA | 5 V 1.2.1 | `(anonymous instance)` | Module case |
| EGA | III 6.1.1 | `(anonymous instance)` | special case |
| SGA | 3 VIIB 3.3.3 | `(anonymous instance)` | Clause |
| EGA | 0 6.1.1 | `Tor_iso_Tor'.tor_flat_isZero` | (a) ⇒ (b) |
| EGA | III 6.5.8 | `Tor_iso_Tor'.tor_flat_isZero` | Affine case |
| SGA | 1 IV 5.2 | `Tor_iso_Tor'.tor_flat_isZero` | B = A: (ii) ⇒ (i) |
| SGA | 1 IV 5.5 | `Tor_iso_Tor'.tor_flat_isZero` | (i)⇒(ii) |
| SGA | 4 XVII 4.1.9 | `Tor_iso_Tor'.tor_flat_isZero` | special case |
| SGA | 6 III 1.5 | `Tor_iso_Tor'.tor_flat_isZero` | special case |
| SGA | 7 VIII 1.2 | `Tor_iso_Tor'.tor_flat_isZero` | special case |
| EGA | III 7.6.11 | `lesShift.comp` | more general |
| EGA | III 7.6.11 | `Tor_iso_Tor'.lesShift00M3` | more general |
| EGA | IV 11.2.3 | `Tor_iso_Tor'.oneIsoTK_comp` | Tor₁ᴬ(M, special case |
| EGA | IV 11.2.3 | `Tor_iso_Tor'.oneIso_torKer` | Tor₁(M, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Tor/Balancing/TorShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 21 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
