# Root data built from orbit sums

Continuation of `RootOrbitWeyl`. It gives the abstract form of the two root systems
of Labesse, *Stable twisted trace formula*, §II.4.2.

## Root data from pairs

`ofPairs B R two refl inj₁ inj₂` is the root datum indexed by a set `R` of pairs in
`X' × Y'` with the perfect pairing `B`. The hypotheses are: `B p.1 p.2 = 2`; `R` is
stable under the reflections `pairRefl B p q = (q.1 - B q.1 p.2 • p.1,
q.2 - B p.1 q.2 • p.2)`; and both projections are injective on `R`. Its roots and
coroots are the two components (`range_ofPairs`). `isReduced_ofPairs` reduces
reducedness to linearly dependent first components.

## The scaled orbit sums

For a twist `T` of a reduced root datum, `cc a` is `c a` if `S a = 1` and `a` otherwise,
and `scale a` is `2` if `S a = 1` and `1` otherwise. So `S (cc a) = 2`,
`scale a * S a = 2`, and `⟨x, (cc a)^∨⟩ = scale a * ⟨x, a^∨⟩` for `θ`-fixed `x`.

`exists_rootDatum` takes lattices `X'`, `Y'` with a perfect pairing `B`, an injection
`ι' : X' → X`, and a map `π : Y → Y'` invariant under `θ'` with
`B x (π y) = ⟨ι' x, y⟩`. It assumes that every `N a` lies in the image of `ι'` and that
`E a` satisfies `ι' (E a) = scale a • N a`. It takes a selection `sel` of indices,
stable under the reflections `W (cc a)` and containing no root `± σ^n (c a)` when it
contains `a` with `S a = 1`. The conclusion is a finite reduced root datum on `X'`, `Y'`
with pairing `B` whose root–coroot pairs are exactly the pairs `(E a, π a^∨)` with `sel a`.
The reflections come from `N_W`, `coroot_W`; injectivity and reducedness come from
`orbit_compare` (`orbit_of_rel`), with `T.flip.orbit_of_forall_eq` for the coroots.
`exists_rootDatum_dual` is the same statement for `T.flip` followed by `RootPairing.flip`,
with roots `π (root a)` and coroots `E a`, where `ι' (E a) = scale a • Nc a`.

## The two selections

The condition `S a = 1` characterizes roots of type 2. The predicate `long a`
characterizes roots of type 3. It means that `a` lies in the orbit of `c b` for
some `b` with `S b = 1` and implies `S a = 2` (`S_of_long`).

For a character `κ` of a lattice `Z` with an
injection `ρ : Z → Y` and elements `nc a` with `ρ (nc a) = Nc a`, `value nc κ a` is
`κ (nc a)`. It is invariant along orbits, inverted by negation, and satisfies
`value (W (cc a) b) = value b / value a ^ ⟨cc a, Nc b⟩` with an even exponent when
`S a = 1` or `a` is long (`even_pairing_cc`).

* `endoSel`: the value is `-1` on long roots and `1` on the others.
* `preSel`: the value is `-1` when `S = 1` and `1` otherwise.

`endoSel_W`, `preSel_W`, `endoSel_hex` and `preSel_hex` show that both selections
satisfy the hypotheses of `exists_rootDatum` whenever `-1 ≠ 1` in the value group.
