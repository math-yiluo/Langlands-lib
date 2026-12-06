# Pseudo-coherent and perfect algebras

Module `StacksFrontier.RingTheory.PseudoCoherentMap.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines pseudo-coherent and perfect algebras and ring maps through resolutions over finite-variable polynomial algebras. It proves that pseudo-coherence is independent of the presentation and implies finite presentation.

## Definitions and results

- `Algebra.PseudoCoherent A B` requires a surjective `A`-algebra map `α : P → B` from a polynomial ring `P = A[x₁, …, xₙ]` such that the `P`-module `P ⧸ ker α` has a resolution by finite free `P`-modules. The resolution may have infinitely many nonzero terms.
- `Algebra.Perfect A B` adds a finite projective dimension bound (`HasProjectiveDimensionLE`) for `P ⧸ ker α` over the same `P`. A perfect algebra is pseudo-coherent (an instance). `RingHom.PseudoCoherent` and `RingHom.Perfect` apply these definitions to the algebra structure that a ring map induces.
- `Algebra.PseudoCoherent.finitePresentation` (an instance) gives finite presentation, hence finite type, and `RingHom.PseudoCoherent.finitePresentation` is the same for ring maps. `Algebra.PseudoCoherent.nonempty_finiteFreeModuleResolution` gives the resolution over every surjective finite polynomial presentation. `Algebra.PseudoCoherent.equiv` and `Algebra.Perfect.equiv` transport both notions along `A`-algebra isomorphisms.
- For `A` and `B` in one universe: `Algebra.pseudoCoherent_iff_exists_isModuleRelativelyPseudoCoherent` identifies pseudo-coherence with finite type together with `B` being pseudo-coherent relative to `A` as a module over itself (Stacks 0675; `Algebra.pseudoCoherent_iff_isModuleRelativelyPseudoCoherent` assumes finite type), and `Algebra.perfect_iff_pseudoCoherent_and_exists_finite_projective_resolution` identifies perfectness with pseudo-coherence together with a bounded resolution of `B` by finite projective modules over some finite polynomial presentation.

Degrees 0 and 1 of a finite free resolution make the quotient a finitely presented module, so the kernel is finitely generated. Presentation independence compares resolutions after replacing `B` by a copy in the universe of `A`. The projective criterion shortens a finite free resolution at the projective dimension bound.

## Watch for

The quotient formulation lets `A` and `B` live in different universes; the comparisons stated on `B` itself need one universe. The relative comparison uses the model of the derived category that `PseudoCoherence.IsModuleRelativelyPseudoCoherent` fixes. `RingHom.IsPerfectRingMap` is a separate predicate: pseudo-coherence together with finite Tor dimension of `B` over `A`, read through a supplied derived tensor product and its certificate. The comparisons of `Algebra.Perfect` with finite Tor dimension that the docstrings cite are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [067H](https://stacks.math.columbia.edu/tag/067H) | `Algebra.PseudoCoherent` | (1) |
| [067H](https://stacks.math.columbia.edu/tag/067H) | `Algebra.Perfect` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 4.1 | `Algebra.Perfect` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PseudoCoherentMap/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
