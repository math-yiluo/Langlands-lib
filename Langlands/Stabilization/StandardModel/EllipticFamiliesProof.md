# Proof of the elliptic pair constructions

The theorem `ellipticFamilies` proves `EllipticFamiliesStatement` from the
module `Langlands.Stabilization.StandardModel.EllipticFamilies`. The
analytic content is all in the hypotheses. The proof does two things. It
turns the geometric weight identity `HasBarredWeight` into the weighted
comparison `CriticalBalance.Weighted` on the finite elliptic set of the
component terms. It then feeds this comparison to the ordinary identity of
`CriticalBalance.Identities` and packages the result, together with
`FamilyPlace.Ready`, as the two pair records.

## The elliptic set

Fix the data and a `ClassicalComparison` `hc`. Its field `terms` is
`X.Identities hs ha`. The second conjunct of `ComponentForms.Identities`
says that a component `x` lies in the finite set `(X.terms hs ha).ell`
exactly when it lies in the geometric elliptic set
`ψ.ellipticSet X.barred`. Every step below uses this equivalence.

## `Weights`

*Elliptic case.* Let `c` be rational with `HasBarredWeight D ψ X.barred h c`.
For `Weighted` on the set `(X.terms hs ha).ell` with constant `c`, take
the two rational witnesses to be `arthurCoefficient D` and the
`classicalConstant` of the outer stabilizer
`outerStabilizer (J.datum g.val) ψ` and of `ψ.Components`. The field
`coefficient` of `hc` gives the trace coefficient `B.iota g.val`, and the
field `compared` gives the comparison of the distributions at this
constant. For the pointwise identity at a component `x`, the left side is
the left side of `HasBarredWeight` at `x`. The weight is conditional on
membership in the geometric elliptic set, and the elliptic set equivalence
rewrites the condition of the `if` (`if_congr`) into membership in the
finite set.

*Full set.* Suppose in addition that the geometric elliptic set is
`Set.univ`. Extensionality and the elliptic set equivalence give
`(X.terms hs ha).ell = Finset.univ`. The elliptic case, rewritten along
this equality, gives `Weighted` on `Finset.univ`.

*Singleton.* Suppose the geometric elliptic set has exactly one element
`x`. Then a component `y` is in the finite set exactly when `y = x`, so
the finite set is `{x}` by extensionality.

*Labels.* Suppose the geometric elliptic set is the coercion of the image
of `ell1 q n` under the chosen isomorphism `loc`. Extensionality and the
elliptic set equivalence give the same image as finite sets. After the
rewrite, the remaining membership equivalence holds by definition.

## The two pairs

Fix `U`, the surjectivity `he`, the place expansion `H`, the critical
identities `hid`, the equality `Away` at `{g.val}` and the hypothesis
`FamilyPlace.Ready Q.spectral H`, where `Q` is the
`FamilyTraces.families` of the statement. Fix `q` and `n` with
`1 ≤ q ≤ n` and `1 < n`.

*Arthur.* Given a positive rational `c` and its geometric weight identity,
the elliptic case of `Weights` and `Away` let the field `ordinary` of
`hid` give, for every family `Y`, the identity
`Q.spectral.lhs Y = c * C.signedSum C.ell (Q.member Y)` with
`C = X.terms hs ha`. The private lemma `arthur_pair` builds the
`ArthurSummed.EllipticPair` with terms `C`, counts `q` and `n`,
spectral side `Q.spectral`, constant the real cast of `c` and place `H`.
Positivity of the constant follows from that of `c` by a cast
(`exact_mod_cast`). Genericity, the embedding of the spectral side and the
four local properties of the place are the fields of `FamilyPlace.Ready`;
its supplementary vanishing gives the field `vanishing`. The equalities and
the two `HEq` conclusions of `Arthur` hold by `rfl`.

*Mok.* Given the half weights `Q.iota e = 1 / 2`, the geometric weight
identity with constant `1 / 2 ^ (q + n - tIndex q n + 1)` and a chosen
isomorphism `loc` whose image of `ell1 q n` is the geometric elliptic set,
the field `ordinary` of `hid` gives the ordinary identity with the rational
constant `1 / 2 ^ (q + n - tIndex q n + 1)`. The private lemma `mok_pair`
builds the `MokSummed.EllipticPair` from the terms `C`, the same `loc`,
the families `Q` and the place `H`. The equality `ell_eq` is the labels
case of `Weights`. The field `identity` asks for the complex constant
`1 / 2 ^ (q + n - tIndex q n + 1)`, and `simp` with `Rat.cast_div`,
`Rat.cast_one`, `Rat.cast_pow` and `Rat.cast_ofNat` moves the cast from the
rational constant onto it. The local properties are again the fields of
`FamilyPlace.Ready`. The conclusion `Mok` equates the dependent pair of the
record's terms and isomorphism with `⟨C, loc⟩`, and this holds by `rfl`.
So the chosen labelling is the one in the record, and the `HEq`
conclusions for the families and the place hold by `HEq.rfl`.

The main theorem raises `maxHeartbeats` to the finite value 600000.
