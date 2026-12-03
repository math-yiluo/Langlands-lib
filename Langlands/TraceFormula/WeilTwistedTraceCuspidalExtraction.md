# A σ-stable cusp from a nonzero twisted trace on `Res_{L/K} GL_{r+1}`

Throughout, `L/K` is a finite extension of number fields, the adelic additive quotient of `L`
is compact, `σ ∈ Gal(L/K)`, `W = Res_{L/K} GL_{r+1}` is connected reductive, and `T → W` is a
central split torus with injective character restriction of finite-index image. `S` is the
full almost-everywhere cuspidal subspace of `L²` of the positive rational quotient of
`W(𝔸_K)`, with its right regular action `π`, and `ν` is a Haar measure on `W(𝔸_K)`. `Θ` is the
adelic automorphism of `W(𝔸_K)` induced by `σ` (`adelicAut K (unitGaloisAut K L GLᵣ σ)`),
assumed to preserve the positive rational subgroup and the quotient measure, and `IΘ` is the
induced twisting operator on `L²`. For a `ν`-integrable function `f` on `W(𝔸_K)`, `R(f)` is
its integrated action on `L²` (`haarQuotientL2IntegratedAction`).

Two further inputs are explicit hypotheses of the Lean statement, because the cuspidal
subspace `S` and the action on the positive rational quotient are built from them: a proof
`hPD` of `ParabolicDynamicStatement` (the dynamic description of parabolic subgroups), and
right invariance of the Haar measure `Measure.haar` on the norm-one subgroup
`normOneSubgroup K W`. The Library proves both: `Langlands.GroupScheme.parabolicDynamic`
supplies the first, and `Langlands.Global.AdelicGroupPoints.normOneHaarRightInvariant`
supplies the second for the smooth connected affine group `W`.

## Statement

`WeilTwistedTraceCuspidalExtractionStatement`, proved by `weilTwistedTraceCuspidalExtraction`.
Suppose that `R(f)` is trace class, that its range lies in `S`, and that
`tr (R(f) ∘ IΘ) ≠ 0`. Then there are a cuspidal operator realization `R` of `GL_{r+1}` over `L`
and a spectral presentation `D` of `R`, with local spaces in a universe `uW` chosen freely,
such that

* `R` has unitary central character (`HasUnitaryCentralCharacter`) and its class is
  `σ`-stable (`R.isoClass.IsGaloisStable σ`);
* every local component of `D` is irreducible and admissible;
* for every finite place `v` of `K` and every Haar measure `μv` on `GL_{r+1}(K_v ⊗_K L)`, let
  `ρv` be the tensor product of the local components of `D` at the places of `L` above `v`,
  a representation of `GL_{r+1}(K_v ⊗_K L)` through the components `K_v ⊗_K L → L_w` of
  `finiteTensorMap v` (`tensorPullbackRepresentation`, as in
  `WeilGeneralLinearCuspidalLocalTensorTraceStatement`), and `σv = id ⊗ σ`. Then `ρv` is
  admissible, and there is an isomorphism `A` of `ρv` onto `ρv^{σv}` (`SigmaIntertwiner`) such
  that `tr (ρv(fv) ∘ A) ≠ 0` (`twistedDistribution μv ρv _ A fv ≠ 0`) whenever
  `f g = fv (g_v) * fw g` for all `g`, where `fv` is a Schwartz–Bruhat function on
  `GL_{r+1}(K_v ⊗_K L)`, `g_v ∈ W(K_v)` is read in `GL_{r+1}(K_v ⊗_K L)` through
  `localPointsEquiv`, and `fw` is invariant under right translation by `W(K_v)`.

The isomorphism `A` depends on `v` and `μv` only, not on the decomposition of `f`.

## Proof

The reductivity hypothesis supplies affineness of the Weil restriction and
local finite type of its structural morphism. The proof uses these facts to
form the adelic actions and the spectral expansion.

1. `weilGeneralLinearCuspidalTwistPermutation`, applied to the automorphism
   `unitGaloisAut K L GLᵣ σ` of `W`, gives a Hilbert-sum decomposition of `S` into irreducible
   closed summands, indexed by a set `A`, and a permutation `τ` of `A` such that `IΘ` carries
   each summand `P` into `τ P`.
2. The twisted part of `groupSchemeTwistedCuspidalSpectralExpansion` writes
   `tr (R(f) ∘ IΘ)` as the sum, over the summands with `τ P = P`, of the traces of the
   compressions to `P` of the compression to `S` of `R(f) ∘ IΘ`; these compressions are trace
   class. A sum of zero complex terms is zero, so the nonzero sum gives an
   element of the subtype of fixed points of `τ` with nonzero trace. Equality
   `τ P = P` for its underlying summand transports the twist containment to
   `P` itself.
3. `weilGeneralLinearCuspidalSummandRealization` gives a cuspidal operator realization `R`
   over `L` and a linear map `Ψ` from its space to `S` sending each vector to the `L²` class
   of the function it induces on the quotient of `W(𝔸_K)` (`IsWeilFormClass`), with the closure
   of the image of `Ψ` equal to `P`. The inclusion of the range in its
   closure shows that `Ψ` takes values in `P`.
4. `weilCuspidalRealization_hasUnitaryCentralCharacter` gives the unitary central character
   and `weilFixedSummandGaloisStable` the `σ`-stability of the class of `R`.
5. `cuspidalIrreducibleAdmissibleFiniteSliceExistence` and
   `CuspidalOperatorRealization.exists_presentation_of_finiteSlice` give a spectral
   presentation of `R` with all local components irreducible and admissible, and
   `CuspidalSpectralPresentation.exists_small` moves its local spaces to the universe `uW`,
   keeping these properties. This is `D`.
6. At a finite place `v`, the twisted part of `weilGeneralLinearCuspidalLocalTensorTrace`,
   applied to `P`, `R`, `Ψ` and `D`, gives the admissibility of `ρv`, an isomorphism `A` and a
   functional `C` with `tr (compression of R(fv · fw) ∘ IΘ to P) = tr (ρv(fv) ∘ A) · C fw` for
   every decomposition as above. The proof views the compression to `P` as a
   function of the integrable test. Equality `f g = fv (g_v) * fw g` identifies
   its trace and trace-class property with those for the factored test. The
   product on the right is therefore nonzero, so `tr (ρv(fv) ∘ A) ≠ 0`.

## Origin

The spectral factorization and the extraction of a cusp follow Henniart–Lemaire, *Changement
de base et induction automorphe pour GLₙ en caractéristique non nulle* (2011). In II.6.4
(printed p. 120) the twisted trace of the cuspidal spectrum is written as a sum, over the
`σ`-stable cuspidal representations, of products of local twisted traces. In II.6.16 (printed
pp. 131–132) a nonzero twisted trace is used to select a `σ`-stable cuspidal representation
whose local twisted traces are then all nonzero. Arthur–Clozel, *Simple Algebras, Base Change,
and the Advanced Theory of the Trace Formula* (1989), Chapter 1, §6.3 (printed pp. 56–57)
makes the same extraction in its setting, with a pseudo-coefficient at a distinguished place
and a fixed central character. In such globalizations the nonzero global twisted trace,
which is the hypothesis here, is obtained on the geometric side. Arthur–Clozel, Chapter 1,
Lemma 2.5 and its proof (printed pp. 14–15) give the identity used there: under the split
test hypotheses the full and the cuspidal twisted traces agree, and the trace is a sum over
rational twisted conjugacy classes of products of local twisted orbital integrals.

The statement is derived content. It is formulated for this Library's operator realizations
of `Res_{L/K} GL_{r+1}` and `GL_{r+1}` over `L`, without a fixed central character.
