# Restricted tensor product trace factorization with the exact Haar constant (proof)

The theorem `Langlands.TraceFormula.groupSchemeL2ExactRestrictedTraceFactorization` proves
`Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement`.
[Statement](GroupSchemeL2ExactRestrictedTraceFactorizationStatement.md)

For an irreducible closed invariant subspace `P` of `L²([G])`, it gives the local factors `ρ p`,
the archimedean factor `σ`, the finite set `Ebad` and a real `c > 0`. Three properties hold:
`μp p (U p) = 1` for finite places `p ∉ Ebad`; the box-volume identity
`Measure.haar {y | y_∞ ∈ W ∧ ∀ p, y_p ∈ U p} = c · μinf W · ∏_{p ∈ Ebad} μp p (U p)` for
measurable `W` of finite positive `μinf`-measure; and the trace formula
`tr (P R(f) P) = c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)` for restricted tensor product test
functions `f`.

## The Lean proof

The proof is one application of `groupSchemeL2ExactRestrictedTraceFactorizationReduction`,
which proves `GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement`: the target
follows from three local inputs. [Reduction](GroupSchemeL2ExactRestrictedTraceFactorizationReduction.md)
The three inputs are the following theorems.

- `Langlands.finitePlaceFactorOccurrence`, at universe levels `0, 0, 0`, proves
  `FinitePlaceFactorOccurrenceStatement`. At every finite place `p` it gives an irreducible
  admissible representation `ρ p` of `G(F_p)` with a nonzero equivariant map into `P`.
  [Finite places](../Representation/Unitary/FinitePlaceFactorOccurrenceProof.md)
- `Langlands.infiniteFactorOccurrence`, at universe levels `0, 0, 0`, proves
  `InfiniteFactorOccurrenceStatement`. It gives a nonzero closed `G(F_∞)`-invariant subspace
  of `P` on which `G(F_∞)` acts irreducibly; this is the archimedean factor `σ`.
  [Archimedean factor](../Representation/Unitary/InfiniteFactorOccurrenceProof.md)
- `Langlands.Hecke.integralFamilyCornerCommutativity`, at universe level `0`, proves
  `Langlands.Hecke.IntegralFamilyCornerCommutativityStatement`. The Hecke corners of the
  integral family `U` are commutative at almost every finite place. The reduction puts the
  remaining places into `Ebad` and uses commutativity to show that, for `p ∉ Ebad`, the
  `U p`-fixed vectors of `ρ p` form a line.
  [Hecke corners](../Representation/Hecke/IntegralFamilyCornerCommutativityProof.md)

The universe levels are those at which the reduction statement uses its inputs.

Within the reduction, the constant `c` is the positive scalar from the compact-tail splitting
of `Measure.haar` for `Ebad` (`RestrictedTensor.exists_uniformTailSplit_box`). The same scalar
appears in the box-volume identity and in the trace formula for every finite set `S ⊇ Ebad`.
