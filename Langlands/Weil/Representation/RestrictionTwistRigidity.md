# Twists that fix a representation with irreducible restriction

`Langlands.FiniteRepresentation.eq_one_of_equiv_twist_of_isIrreducible_restrict` proves:
let `ι : H →* G` be a group homomorphism, `A` a finite-dimensional complex representation of
`G` whose restriction `restrict ι A` along `ι` is irreducible, and `χ : G →* ℂˣ` a character
with `χ (ι x) = 1` for every `x : H`. If `A` is equivalent to its twist `twist χ A`, then
`χ = 1`.

The groups are in independent universes `uG`, `uH`, and the carrier of `A` in `uV`.

## Proof

Let `e : A ≃ twist χ A` be the equivalence, so `e (g • v) = χ(g) · g • e v` for all `g : G`.
Because `χ` is trivial on the image of `ι`, the same linear map `e` commutes with the action
of `H` and is an endomorphism of the irreducible representation `restrict ι A`. Schur's lemma
in the form `CyclicRestriction.end_eq_smul_one` makes it a scalar `c`. The scalar is nonzero:
an irreducible representation is nontrivial, and `e` is injective. For a nonzero vector `v`
and any `g`, the intertwining identity gives `c · g • v = χ(g) · c · g • v`, and
`g • v ≠ 0`, so `χ(g) = 1`.

## Use

This is a standard consequence of Schur's lemma used in Clifford theory. For a cyclic
extension `E/F` of prime degree it shows: if a representation of `W_{L/F}` restricts
irreducibly to `W_{L/E}`, then it is not equivalent to its twist by a nontrivial character of
`W_{L/F}` that is trivial on `W_{L/E}`. The module
`HenniartMonomialCyclicTransferNonContainedCase` applies it in that form.
