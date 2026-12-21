# The continued operator in every proper term

`standardTerms` proves [the classwise assembly statement](StandardTerms.md).
It supplies the standard factor in Mœglin and Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1205.

Fix `StandardTermsData` and a measure for the test operator. For each
regular class $i$ over $l$, apply [`standardAtZero`](StandardAtZeroProof.md)
to the compatible pair $Q_i,P_l$. Choose the unitary
$I_i=M_{P_l\mid Q_i}(0)$ from the completed space of $Q_i$ to that of
$P_l$. Keep its `IsStandardAtZero` proof, which identifies its value on
each represented inducing form with every regular expansion evaluated at
zero. These choices require no continuity in the index.

Apply [`standardAtZeroAction`](StandardAtZeroActionProof.md) to the
given right actions, $I_i$ and this agreement. Its second conclusion
at the common character $\xi$ supplies `intertwines` for
`StandardTermsData.assemble`. The `intertwiningOp` field of the resulting
`ProperTerms` reduces to $I_i$, so the same agreement proves the last
assertion directly.

The assembly retains both realizations and the selected isotypic parts
of the $\xi$-twisted action on $P_l$. It also retains the given transfer
$\gamma_\omega$ from $P_l$ to $Q_i$. Thus `ProperTerms.twistOp` acts by
$I_i\circ\gamma_\omega$ in this class.
