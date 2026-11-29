# The spectral comparison at a place with one place above in degree one

Module `Langlands.TraceFormula.DegreeOneStableCuspidalSpectralComparison`, namespace
`Langlands.TraceFormula`. It contains

- the proposition `CyclicStableCuspidalSpectralComparisonDegreeOneStatement.{uF, uE, uV, uW}`;
- its proof `cyclicStableCuspidalSpectralComparisonDegreeOne`.

## Statement

Let `F : Type uF` and `E : Type uE` be number fields with compact adele quotients, and
`σ : E ≃ₐ[F] E` with `IsCyclicAlgebra σ 1`, so that `E/F` has degree one. Let
`v : Langlands.Global.FinitePlace F` and `w : FinitePlacesAbove E v`. Let
`T : CuspidalOperatorRealization E r` have unitary central character, and let
`P : CuspidalSpectralPresentation.{uE, uW} T` have irreducible and admissible local component
at `w.1`. Then the conclusion of `CyclicStableCuspidalSpectralComparisonStatement` holds for
these data with `l = 1`. The conclusion was copied from that statement with `l` replaced by
`1`; the five `AddCommGroup` instances are that module's own constants, made local. In detail:
there are `k`, cusps `S i` over `F` with unitary central character, each having `T.isoClass`
as weak base change, with presentations `D i` irreducible and admissible at `v`. With the
target's local instances at `v` and its `σv` and `PiV`, there are admissibility proofs, a
σv-intertwiner `A` of `PiV`, coefficients `a i` and Haar measures `μF`, `μE` such that
`twistedDistribution μE PiV hP A φ = Σ_i a i · Character.distribution μF π_{i,v} f` for all `φ`,
`f` that are concordant for `σv` and `1`, with `φ` σv-regularly supported, `f` regularly
supported and `det g` a norm wherever `f g ≠ 0`.

The other hypotheses of `CyclicStableCuspidalSpectralComparisonStatement` are not needed in
degree one. These are the splitting conditions, the uniqueness of `w`, the places `v₁`, `v₂`
and supercuspidality there, and the Galois stability of `T`. So that statement's case `l = 1`
follows from this one by dropping them.

## Proof

Write `F_v = v.adicCompletion F`. From `IsCyclicAlgebra σ 1` we get `Module.finrank F E = 1` and
`σ = 1` (`IsCyclicAlgebra.pow_eq_one`).

**Global part.** The Library's `Langlands.Automorphic.degreeOneCuspidalDescent` (module
`Langlands.Automorphic.DegreeOneCuspidalDescent`) gives a cusp `S` over `F` with unitary
central character, with `T.isoClass` as weak base change. It also gives a presentation `D`
irreducible and admissible at `v`, and a topological isomorphism
`a : GL_{r+1}(F_v) ≃ₜ* GL_{r+1}(E_w)`. The isomorphism `a` equals base change followed by the
`w`-component of `finiteTensorMap v`, and `D`'s local component at `v` is equivalent to
`P`'s local component at `w` composed with `a`. Take `k = 1`, `S i = S` and `D i = D`. The
proof destructures the existential one component at a time, and calls `beta_reduce` after
inserting `fun _ => S` and `fun _ => D`, to keep the unification of the local predicates fast.

**Base change at `v`.** Since `finrank F_v (F_v ⊗_F E) = finrank F E = 1`
(`Module.finrank_baseChange`), `algebraMap F_v (F_v ⊗_F E)` is bijective
(`Module.Free.bijective_algebraMap_of_finrank_eq_one`). The resulting algebra isomorphism and
its inverse are continuous for the module topologies (`IsModuleTopology.continuous_of_linearMap`).
`BaseChange.generalLinearRingEquiv` then gives `eb : GL_{r+1}(F_v) ≃ₜ* GL_{r+1}(F_v ⊗_F E)`, and
`eb g = baseChange g` holds entrywise by definition.

**The representation `PiV`.** For every `x`, the matrix map in `PiV` sends `x` to
`a (eb⁻¹ x)`, because `x = eb (eb⁻¹ x) = baseChange (eb⁻¹ x)`. Hence
`PiV = Π_w ∘ c` with `c = eb⁻¹ ≫ a`, a topological group isomorphism. So `PiV` is admissible
(`isAdmissible_comp_continuousMulEquiv`) and irreducible
(`isIrreducible_comp_continuousMulEquiv_iff`).

**σv, the intertwiner and the measures.** With `σ = 1`, `σv = Algebra.TensorProduct.congr
AlgEquiv.refl AlgEquiv.refl = 1` (`Algebra.TensorProduct.congr_refl`). It follows that
`IsCyclicAlgebra σv 1`: finiteness is an instance; the rank is one; `F_v ⊗_F E` is reduced
because it injects into the field `F_v` (`isReduced_of_injective`); `σv` has order one; and
every element is in the image of `algebraMap`. The intertwiner `A` is the identity linear
equivalence: since `σv = 1`, `entrywiseAut σv` is the identity (`entrywiseAut_one_apply`). The
coefficient is `a 0 = 1`, `μF` is `Measure.haar`, and `μE = μF.map eb`, a Haar measure by
`ContinuousMulEquiv.isHaarMeasure_map`.

**The identity.** Since `A.toLinearMap = 1`, `twistedDistribution_one` turns the left side into
`Character.distribution μE PiV hP φ`. The right side is `Character.distribution μF π_v hπ f`
(`Fin.sum_univ_one`, `one_mul`). The local character comparison in degree one,
`Langlands.BaseChange.degreeOneLocalCharacterComparison` (module
`Langlands.BaseChange.DegreeOneLocalCharacterComparison`), is applied at the universes `uF`,
`max uF uE` and `uE` (those of `F_v`, of `F_v ⊗_F E` and of the carrier of a local component
over `E`), with `K = F_v`, `L = F_v ⊗_F E`, `e = eb` and `τ = PiV`. Its characteristic-zero
hypothesis holds because `F_v` contains the number field `F`
(`charZero_of_injective_algebraMap`). It rewrites the left side as
`Character.distribution μF (PiV ∘ eb) h₀ f`. Finally `PiV ∘ eb = Π_w ∘ a`, so the equivalence
of `π_v` with `Π_w ∘ a` is an equivalence `π_v ≃ PiV ∘ eb`. Equivalent admissible
representations have the same character (`Character.distribution_eq_of_equiv`).

The proof runs with `maxHeartbeats 1600000`.
