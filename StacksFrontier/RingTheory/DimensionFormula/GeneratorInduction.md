# The dimension formula for finite type domain extensions

Module `StacksFrontier.RingTheory.DimensionFormula.GeneratorInduction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an injective map of domains R → S with R noetherian and S of finite type over R, let q be a prime of S lying over p in R. The dimension formula compares the height of q plus the transcendence degree of κ(q) over κ(p) with the height of p plus the transcendence degree of S over R.

- `height_add_trdeg_residue_le` bounds the sum at q above by the sum at p.
- `height_add_trdeg_residue_ge` gives the other inequality under universal catenarity of R, supplied as `hcat`. `height_add_trdeg_residue_eq` combines the two.
- `height_map_quotient_add_height_le` bounds the height of n plus the height of Q̃ modulo n by the height of Q̃ for nested primes n ⊆ Q̃. `affine_line_height_add_trdeg_le` bounds the height of a prime F of D[X] plus the transcendence degree of D[X]/F over the domain D by one when F contracts to zero.

The proof contracts q to subalgebras obtained by adjoining one generator at a time from a finite generating set. The one-generator inequalities combine because the transcendence degrees add in the ring and residue-field towers. The catenary direction uses `single_generator_step`. For the other direction the polynomial case uses going down and the affine-line bound, and the quotient case uses the height inequality for nested primes.

The private induction lemma takes the one-generator formula as `hstep` and the required condition on intermediate rings as `hgood`. The public theorems discharge both inputs. The sums are in ℕ∞, with finite cardinal transcendence degrees converted by `Cardinal.toNat` and the residue-field action set by `Ideal.ResidueField.algebraOfLiesOver`. The height-one fiber result discussed in the comments belongs to `StacksFrontier.RingTheory.Ideal.Over.HeightOne`.

Stacks Project, Tag 02IJ and Tag 02MA. EGA 0 16.1.4 and EGA IV 5.5.6, 5.5.7, 5.5.8, 5.6.5 and 13.3.4.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02IJ](https://stacks.math.columbia.edu/tag/02IJ) | `height_add_trdeg_residue_le` |  |
| [02IJ](https://stacks.math.columbia.edu/tag/02IJ) | `height_add_trdeg_residue_eq` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 13.3.4 | `height_add_trdeg_residue_ge` | Inequality dim O_{Y_j |
| EGA | IV 5.5.6 | `height_add_trdeg_residue_ge` | partial |
| EGA | IV 5.5.7 | `height_add_trdeg_residue_ge` | (ii) |
| EGA | IV 5.5.8 | `height_add_trdeg_residue_ge` | partial |
| EGA | IV 5.6.5 | `height_add_trdeg_residue_ge` | partial |
| EGA | 0 16.1.4 | `height_map_quotient_add_height_le` | special case |
| EGA | IV 5.5.6 | `affine_line_height_add_trdeg_le` | partial |
| EGA | IV 13.3.4 | `height_add_trdeg_residue_le` | partial |
| EGA | IV 5.5.6 | `height_add_trdeg_residue_le` | partial |
| EGA | IV 5.5.7 | `height_add_trdeg_residue_le` | more general |
| EGA | IV 5.5.8 | `height_add_trdeg_residue_le` | more general |
| EGA | IV 5.6.5 | `height_add_trdeg_residue_le` | special case |
| EGA | IV 13.3.4 | `height_add_trdeg_residue_eq` | special case |
| EGA | IV 5.5.6 | `height_add_trdeg_residue_eq` | special case |
| EGA | IV 5.5.7 | `height_add_trdeg_residue_eq` | special case |
| EGA | IV 5.6.5 | `height_add_trdeg_residue_eq` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DimensionFormula/GeneratorInduction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `adjoin_insert_isOneGenerator'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 16 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
