# Forms with infinite cyclic fundamental group

Let \(G,H\) be connected reductive groups over a number field \(F\) and
suppose that they are isomorphic over \(\bar F\). If \(H\) has simply
connected derived group and \(\pi_1(H)\simeq\mathbb Z\) as an integral
module, `shaOrder_of_geometricLine` gives both `HasShaOrder` for \(G\)
and triviality of its number-field Hasse kernel. In particular the
geometric isomorphism may define an outer form.

## Proof

`geometricFundamentalEquiv` is the underlying integral comparison in
`Singular.innerFundamental`. Only its geometric part is needed here.
`exists_matchesTori` supplies an isomorphism of maximal tori after
conjugation. It and its inverse preserve coroot images by
`MatchesTori.mem_corootImage`, so the cocharacter equivalence descends
to an equivalence of the quotients. This argument makes no claim about
equivariance for the two Galois actions.

For the derived groups, formation of the derived subgroup commutes with
field extension. The ambient isomorphism therefore induces an isomorphism
of geometric derived groups by `IsDerivedSubgroup.mapIso`. Applying
`isSimplyConnected_fieldExtension_iff` in both directions proves
`simplyConnectedDerived_of_geometricIso`.

On any integral line, conjugating endomorphisms into coordinates gives
the multiplicative monoid of integers. An action of a group thus gives
the character `lineSign` into \(\mathbb Z^\times\) with exactly the
original kernel. The quotient is isomorphic to a subgroup of a group of
order two. Apply `cyclic_of_line` to the Galois action on \(\pi_1(G)\)
in the transported coordinates. Then `shaOrder_of_cyclic` supplies the
equality of localization orders and `shaOrder_iff_hasse_of_cyclic`
supplies the Hasse principle.
