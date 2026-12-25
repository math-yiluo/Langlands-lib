# Proof of the grouping of ordinary discrete traces

The theorem `familyTraces` proves `FamilyTracesStatement` from the module
`Langlands.Stabilization.StandardModel.FamilyTraces`. All the analytic
content comes from the implication hypotheses. The proof itself is a
regrouping of the character sum given by `HeckeWeightsStatement`, by the
simple datum of each summand.

## Surjectivity and models

Apply `HeckeFamilyStatement` (with `HeckeLevelsStatement` and
`FamilyProjectionStatement`) to the system `B`, the data `J.datum`,
`J.ell`, `J.σ`, admissibility and symmetric transfer. Its fourth
conclusion says that at every member `e` with `J.system.Lifts e`, the
projection `J.system.member e` is surjective. This gives the first
conjunct. Apply `HeckeWeightsStatement` (with `HeckeMultiplicityStatement`,
`LeadingOrbitSumsStatement` and `HeckePositiveStatement`) to `J`, `t`,
`c` and `J.Traceable t c`. It gives `Nonempty (J.Models t c)`, the second
conjunct. For every choice of models `π` it also gives three facts about
the positive expansion `J.expansion t c π`: each of its pieces at an
ambient datum `e` equals `J.traced t c e`, it is bounded under
`J.Bounded t c`, and finite multiplicity makes all its coefficients
strictly positive. The proof does not use the vanishing conclusion of
`HeckeWeightsStatement`.

Fix `hs`, `ha`, a member `e` with surjective projection `he`, the forms
`X` and models `π`. Let `Q` and `H` be `families` and `expansion`. Then
`Q.spectral.Embeds` is `he` itself: both say that every test is the
member of some family.

## The pieces

The private lemma `weighted` shows that for a simple datum `g`,
`B.iota g * trace J t c g Y = J.traced t c g Y`. The membership
`g ∈ J.simple` selects the first branch of the `dite` in
`HeckeSystem.SimpleFamily.traced`, and that branch is the weighted
`trace` by definition. Since `Q.spectral.piece g Y` is
`B.iota g * trace J t c g Y`, this gives the fourth conjunct.

For `Presents`, fix `g ∈ U`. The private lemma `compare_piece` rewrites
the piece of `J.expansion t c π` at the ambient datum `g` as the sum over
the isotypic indices `l` with `part J t c U hU l = g`. This is termwise
congruence in the `tsum`. The coordinate of `l` equals `g` exactly when
`part l = g`, by subtype extensionality twice: `part l` keeps the simple
datum `l.1` and only adds the proof that it lies in `U`. `H` uses the
identity on families. The coordinate of `part l` in `H` is the coordinate
of `l` in `J.expansion t c π`, and the representations and coefficients
are the same. So the terms of `H` are, by definition, those of
`J.expansion t c π`. Then `Presents` is the chain `Q.spectral.piece g Y =
J.traced t c g Y`, the piece of `J.expansion t c π` at `g`, and
`compare_piece`.

The same equality of terms gives `H.Bounded` from the boundedness
conclusion applied to `J.Bounded t c`. It gives the last conjunct from
the strict positivity conclusion, since the coefficients of `H` are
those of `J.expansion t c π`.

## The total sum

`Q.spectral.lhs Y` is the finite sum over `U` of the pieces. By
`weighted` it equals `∑ g : U, J.traced t c g Y`. The private lemma
`regroup` identifies this finite sum with `∑' e, J.traced t c e Y` over
the whole ambient type `E`. Let `U.map emb` be the image of `U` in `E`,
where `emb` forgets the condition `e ∈ J.simple`. If `e` is outside this
image, no isotypic index `l` has `(part l).val.val = e`. So every
indicator in the character sum at `e` is false, the sum is `0`, and
`J.traced t c e Y = 0`. Then `tsum_eq_sum` reduces the ambient sum to the
finite image, and `Finset.sum_map` and `Finset.sum_coe_sort` reindex it
along `emb`. This step needs no summability, and no infinite sums are
interchanged.

The main theorem raises `maxHeartbeats` to the finite value 800000.
