# The spectral comparison for the cuspidal cyclic lift in higher degree from the weak lift (proof)

Module `Langlands.TraceFormula.CuspidalCyclicLiftHigherDegree`, namespace
`Langlands.TraceFormula`. It contains one theorem:

- `cuspidalCyclicLiftSpectralComparisonHigherDegreeReduction :
  CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement.{u, uV, uW}`.

It imports the statement module and `Langlands.TraceFormula.CuspidalCyclicLiftDegreeOne`, from
which it uses the lemma `DegreeOne.split_of_equiv`. Like the statement modules of the spectral
comparison, it makes the five `AddCommGroup` instances of
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement` local instances.

## The proof

After introducing the three hypotheses `hW` (the weak lift), `hDesc` (the descent trace
identity) and `hFib` (the fibre trace equality) and the hypotheses of the higher-degree
comparison, the proof applies `hW`. It obtains `T`, `P`, the unitary central character, the
arithmetic weak base change `hBC`, the residue-degree Satake clause, the split-place
equivalences, the irreducibility and admissibility of all finite components, the σ-stability of
the class of `T` and the supercuspidality of the components above `v₁` and `v₂`. From `hBC`,
`CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff` gives that the class of
`T` is a weak base change of the class of `S`.

The list has one member: `k = 1`, with `T j = T` and `P j = P` for the unique `j : Fin 1`.
After `beta_reduce`, the four global properties of clause 1 are those supplied by the weak lift.

**Split places.** For `v` split with cyclic shift action and `w` above `v`, the weak lift gives an
equivalence `ε` of `completionPlaceAboveRepresentation v w Π_w` with `π_v`.
`DegreeOne.split_of_equiv` turns `ε` and the irreducibility and admissibility of `π_v` into
admissibility of both representations, irreducibility of the pulled-back `Π_w` and equality of
their character distributions for every Haar measure and test function. The clause holds with
`b = 1` and `a = 1`; `Fin.sum_univ_one` and `one_mul` remove the sum over the one-element list.

**Places with one place above.** For `v` with a single place `w` above it, `hDesc` is applied to
`T`, `P`, `v`, `w`, `v₁` and `v₂` with the unitary central character, the σ-stability, the
supercuspidality above `v₁` and `v₂` and the irreducibility and admissibility of `Π_w`. It gives a
cuspidal `S'` with a presentation `D'` such that the class of `T` is a weak base change of the
class of `S'`, an irreducible component `π'_v`, admissibility proofs `hπ'` of `π'_v` and `hP` of
`Π_w` on `GL_{r+1}(K_v ⊗_K L)`, a σ-intertwiner `A` and `c ≠ 0` with the twisted identity
against `π'_v`. The representation of `Π_w` there is the composition of the local component with
`(Pi.evalRingHom _ w).comp (finiteTensorMap v).toRingHom`, which is
`tensorPlaceAboveRepresentation v w` by definition. The clause is proved with `hπ` the
admissibility of `π_v`, the proofs `hP`, the intertwiner `A`, `b = 1` and `a = c`. For a
concordant pair `(φ, f)` with the support and determinant conditions, `hFib` applied to `T`, `S`,
`S'`, `D`, `D'` and `v` gives `tr π_v(f) = tr π'_v(f)`, since `f` is supported on norm
determinants. The goal is then the twisted identity of `hDesc` followed by this equality.

The last step is `refine hid'.trans ?_` followed by
`with_reducible_and_instances exact congrArg (c * ·) hfib.symm`. The three statements declare
their own local `AddCommGroup` instances on the spaces of local components, all
`Submodule.addCommGroup _`, so the terms agree only up to unfolding of these instances. The final
check runs at reducible and instance transparency, which unfolds these instances without
unfolding the character distributions.
