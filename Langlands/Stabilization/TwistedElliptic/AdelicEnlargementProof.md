# Connected enlargement from a torus resolution

`adelicEnlargement` proves `AdelicEnlargementStatement` by applying the
central quotient construction `AdelicPair.nonempty_of_generation` to the
stable centralizer \(I\) and its given torus resolution \(R\). This is the
construction described in [AdelicCosetEnlargement](AdelicCosetEnlargement.md).

The resolution supplies the closed embedding \(I\hookrightarrow G\).
It also supplies a simply connected derived cover of \(I^\circ\). The
definition of that cover includes connected reductivity of \(I^\circ\),
so the construction can use `R.coverI.isConnectedReductive` directly.
No separate application of quasi-semisimplicity is needed here.

`center_inf_stable` identifies the overlap with the center of \(G\) as
the twisted center. To check generation, take any closed subgroup
containing \(I^\circ\) and the twisted center. By
`range_identityComponent_full_le` it contains the identity component of
the full twisted centralizer. Now `range_stableι_le` shows that it
contains \(I\). These are the hypotheses of the construction, which
produces an `AdelicPair R` with the specified torus data.
