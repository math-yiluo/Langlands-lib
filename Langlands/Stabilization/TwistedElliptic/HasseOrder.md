# The order condition from ordinary Hasse duality

Let \(G\) be a connected reductive group over a number field \(F\) in
`Type`. Write \(K(G)\) for `NumberFieldHasseKernel F G` and \(C(G)\) for
`Singular.DualCentreSha hG`. The latter is the degree-one localization
kernel for the complex dual centre. `shaOrder_iff_hasseOrder` expresses
`HasShaOrder hG` as \(\#K(G)=\#C(G)\) by applying `ShaOne.card_eq_hasse`.

`finite_dualCentreSha` applies `Coefficient.kerOneFacts` to the Galois
action on the algebraic fundamental group at the chosen maximal torus.
For cyclic image, the same result gives \(C(G)=0\). Thus in this case
`shaOrder_iff_hasse_of_cyclic` reduces the condition to triviality of
\(K(G)\), using the distinguished point of \(K(G)\).

The complex character group of the finite group \(C(G)\) has the same
order by `AddChar.card_eq`. Its positive order ensures that a matching
`Nat.card` on \(K(G)\) forces finiteness. Consequently
`shaOrder_iff_hasCharacters` makes the order condition equivalent to
existence of a bijection from \(K(G)\) to these characters. This
equivalence of numerical conditions establishes no naturality or
normalization of that bijection. Given such a bijection,
`ShaOne.dualCharacters` pulls it back to adelically trivial classes.

`shaOrders_of_torusTarget` extracts all three order comparisons from
the parametrizations in `Singular.TorusTargetHasseDuality`. If
\(d:D\to G\) represents the derived subgroup, `cocenterQuotientExistence`
provides an actual torus quotient by it. Applying the hypothesis
`Singular.CocenterHasseDuality` for \(i:I\to G\) to this quotient yields
the comparisons for \(G\) and \(I\) in `shaOrders_of_cocenter`.
