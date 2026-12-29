# Character restriction on the regular centralizer

Let \(C\) be the twisted centralizer in the ambient norm-one adelic group
and \(N\) its common kernel of incident flag heights. For an ambient
group character \(\omega\) with commutative target,
`regularCentralizerCharacter` is its restriction to \(C\). The theorem
`character_flagHeightKernel_iff` shows that this restriction is trivial
exactly when \(\omega\) is trivial on \(N\).

First consider the positive points of a maximal split torus in a connected
reductive group. Write the logarithm of such a point in real cocharacter
coordinates. The ambient norm-one condition puts this vector in the
annihilator of the restricted rational characters by
`map_mem_normOne_iff_log_mem_annihilator`. Relative reflection data and
a Weyl-invariant inner product identify this annihilator with the real
coroot span. The logarithm determines a positive torus point, so
`character_cocharacterPoint` gives triviality there. This argument
uses reflection representatives and does not require continuity of the
character. For any map from a split torus, factor it through a split
subtorus, extend that subtorus to a maximal one, and apply functoriality
of positive images.

The section of the normalized centralizer logarithm lands in such a
positive image and lies in the ambient norm-one group. Thus every
character as above kills this section. Dividing any element of \(C\) by
the section at its logarithm leaves an element of \(N\) by
`centralizerLog_eq_iff`. This gives the equivalence.

For circle-valued characters `FlagMeasures.heightWeight_character` now
separates the zero branch from the character-free height integral at
every parameter. The outer orbital summand retains its character.
`integrated_regular_eq_zero_of_centralizer` applies the polynomial
vanishing theorem `integrated_regular_eq_zero` under its continuity,
rational and split-center hypotheses. The criterion here concerns the
centralizer inside the norm-one group.
