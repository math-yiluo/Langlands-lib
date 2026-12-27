# Integration on a local section space

The transition from global operators to local terms in Arthur, *A stable
trace formula I*, §3, pp. 48–49, involves the fixed central character of
§1, p. 14. The following integration construction allows a reducible local
representation, as occurs for induced section spaces.

For a norm-preserving `SectionAction` $R$ on a Hilbert space, `onCompact`
integrates a compact test $g$ on the local height subgroup against $R$. On
vectors this is the Bochner integral of $g(x)R(x)v$. Strong continuity and
compact support give integrability and linearity in the test. `integrated`
first takes the linear compact lift of a level test $f$ and then applies
`onCompact`.

`inner_onCompact` applies the central quotient integral formula whenever $g$
projects to $f$. It evaluates the matrix entry between $u$ and $v$ as the
quotient integral of $f(x)\langle u,R(x)v\rangle$. This also gives
`inner_integrated` for the chosen lift. Equality of all matrix entries
proves `integrated_eq`, so every compact lift gives the same operator.

Suppose the adelic height domain is closed and the local and global measures
satisfy `LevelMeasures`. For an outside fixed model with isometry $i$,
`integrated_eq_compressed` identifies this local operator with $i^*T(f)i$,
where $T(f)$ is the selected global section operator on the lifted level
test. Indeed `FixedAction` gives localization on these vectors, and
`SectionAction.Localizes.inner_lift` evaluates the global matrix entry by
the same local integral. The compressed operator inherits trace class from
the global section operator by the two-sided ideal property.
