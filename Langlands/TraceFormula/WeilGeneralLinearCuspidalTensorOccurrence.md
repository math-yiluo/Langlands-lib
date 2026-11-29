# Occurrence of a finite tensor of local components in a cuspidal realization

Module `Langlands.TraceFormula.WeilGeneralLinearCuspidalTensorOccurrence`, namespace
`Langlands.TraceFormula`. It contains one public theorem and two private lemmas:

- `cuspidalFiniteTensorOccurrence`.

## Setting

`F` is a number field with compact adele quotient, `R : CuspidalOperatorRealization F r` a
cuspidal operator realization for `GL_{r+1}` over `F` and
`D : CuspidalSpectralPresentation.{u, uV} R` a spectral presentation of `R` (module
`Langlands.Automorphic.CuspidalSpectralPresentation`). For a finite place `w`,
`D.localComponent w` is the Library's local component of `R` at `w`, a representation of
`GL_{r+1}(F_w)`. As in `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`,
its carrier has the additive group instance `weilLocalTensorTraceLocalSpaceAddCommGroup`, so the
tensor products below have the same instances as in that statement. `localProjection F (r + 1) w`
is the projection of the finite adelic group `FiniteAdelicGL F (r + 1)` to `GL_{r+1}(F_w)`, and
`R.realization.finiteRepresentation` is the action of the finite adelic group on the forms
`R.Space` of the realization.

## Statement

`cuspidalFiniteTensorOccurrence R D j hj`: let `J` be a finite type in universe `u` and
`j : J → FinitePlace F` an injective map. There is an injective linear map

`f : ⨂_{i : J} (D.localComponent (j i)).Space → R.Space`

such that for every finite adele `g ∈ FiniteAdelicGL F (r + 1)` whose local projection is `1`
at every finite place outside the image of `j`, and every `x`,

`f (⨂_i (D.localComponent (j i)).representation (localProjection (j i) g) x) =
 R.realization.finiteRepresentation g (f x)`.

The same `f` works for all such `g`. The theorem uses a given spectral presentation; it does not
construct one.

## Proof

1. **Finite stages of a restricted tensor product** (private `finiteStageOccurrence`). Let
   `V i` be nonzero spaces with representations `ρ i` of groups `G i`, `H i ≤ G i` subgroups,
   `E` a finite set and `e` a family of vectors such that, at every `i ∉ E`, `e i` is nonzero
   and fixed by `H i` (hypotheses `hne` and `he`; nothing is assumed at `i ∈ E`). For a
   finite set `A`, the Library's `RestrictedTensor.reassemble` identifies the finite tensor
   `Stage A = ⨂_{i ∈ A} V i`, tensored with the restricted tensor product of the factors outside
   `A`, with the whole restricted tensor product. The tail is nonzero by
   `RestrictedTensor.space_nontrivial`. Fix a nonzero tail vector `y`; the map `x ↦ x ⊗ y` is
   injective, as one sees by applying a linear functional taking `y` to `1`
   (`Module.Projective.exists_dual_eq_one`). For an element of the restricted product group with
   identity coordinates outside `A`, `RestrictedTensor.reassemble_natural` shows that the
   global action corresponds to the local operators on the factors in `A` and the identity on
   the tail. So `x ↦ reassemble (x ⊗ y)` is an injective intertwining map.
2. **Reindexing** (private `reindexCongr_map`). For an equivalence `η : I ≃ J` and linear
   equivalences of the factors that intertwine given operators, the composite of
   `PiTensorProduct.congr` and the inverse of `PiTensorProduct.reindex` intertwines the tensor
   products of the operators.
3. **The theorem.** Every local factor `D.localFactor w` is nonzero, by
   `D.presentation.exists_nonzero_localFactor` applied to the nonzero finite slice; this gives
   the nontriviality of all factors required in step 1. Separately, at every finite place
   `w ∉ D.tensorExceptional` the reference vector `D.reference w` is nonzero
   (`D.presentation.reference_nonzero`) and fixed by the local integral subgroup
   `localIntegral F (r + 1) w` (`D.reference_fixed`); these fields say nothing at the places of
   `D.tensorExceptional`, and step 1 needs nothing there. Let `A` be the image of `j` as a finite set. Step 1,
   with the exceptional set `D.tensorExceptional` and the reference vectors `D.reference`, gives
   an injective map of `Stage A` into the restricted tensor product. Step 2 reindexes from `J`
   to `A` and replaces each factor `D.localComponent (j i)` by `D.localFactor (j i)` through the
   inverse of `D.presentation.localComponentEquiv`, which is an isomorphism of representations.
   The map to `R.Space` is then the composite of the presentation's tensor equivalence
   `D.presentation.equiv` onto the finite slice, the slice inclusion
   `D.finiteSlice.inclusion` and the inverse of `R.realization.finiteEquiv`. Each map is
   injective and intertwines the finite adelic action, so the composite does.

## Provenance

Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
part 1 (1979), §2, printed pp. 180–181, defines the restricted tensor product using finite
stages and nonzero reference vectors: a finite stage `⨂_{v ∈ S} W_v` maps to a larger one by
tensoring with the reference vectors at the added places, and the restricted tensor product is
the direct limit. Here `RestrictedTensor.reassemble` and a nonzero vector in the complementary
restricted tensor give the occurrence; the complementary vector need not be a pure tensor of
reference vectors. Flath's Theorem 1, printed pp. 179–180, concerns admissibility and
irreducibility of a tensor product of two factors and is not used in this module. The module
`Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalOccurrence` applies the theorem with the
set of finite places of `L` above one finite place of `K`. This module proves only the
occurrence in the algebraic cuspidal realization; the comparison with the local points of the
Weil restriction, the occurrence in the `L²` summand and the traces are in other modules.

## Dependencies

- `Langlands.Automorphic.CuspidalSpectralPresentation`: `CuspidalSpectralPresentation`,
  `localComponent`, `localFactor`, `presentation`, `finiteSlice`, `reference`,
  `tensorExceptional`, `reference_fixed`.
- `Langlands.Representation.RestrictedTensor.LocalSeparation`: `space_nontrivial`; through it
  `reassemble` and `reassemble_natural` (module `Langlands.Representation.RestrictedTensor.Separation`).
- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`:
  `weilLocalTensorTraceLocalSpaceAddCommGroup`.
