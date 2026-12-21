# A single standard return for the two exchanges of the Borels

`glTwoStandard` proves
[the simultaneous specialization](GLTwoStandard.md) from
[the completed transfer theorem](GLTwoTransferProof.md) by applying
`glTwoStandard_of_transfer` to `glTwoTransfer`. This gives
the standard factor of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1205, for the
ordinary and pinned exchanges in $\mathrm{GL}_2$ over $\mathbb Q$.

The transfer hypothesis includes nonemptiness of the measured Borel
data. For any such data, `standardAtZero` applied to the compatible
pair from the lower Borel $Y$ to the upper Borel $X$ gives regular
expansions, the unitary $I$, uniqueness among agreeing bounded maps,
agreement for the inverse and the adjoint identity. Choose the upper
realized action $B$ using the ordinary exchange.

Both instances of `GLTwoTransfer.HasTransfer` allow this same $B$.
For each automorphism choose the lower realized action for the
transported subgroup and take the resulting family $T_a$. The lemma
`standardTwist_of_transfer` uses `standardAtZeroAction` to intertwine
the lower and upper actions by $I$, including their twists by the
trivial character. On these twisted actions, the pointwise realization
of each $T_a$ gives `IsTwistedTransfer` by
`isTwistedTransfer_of_realizes`. Applying `twistCovariant_trans` now
gives the required covariance of $I T_a$ for every $a$. Thus $I$ and
the upper realization are common to both exchanges even though the
lower models are chosen separately.
