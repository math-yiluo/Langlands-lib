# The endoscopic and pre-endoscopic root data of an admissible torus

In characteristic zero, for a geometric datum `g : Geom T` and `κ : T.DualPoint`:

* `rootOf`, `normsOf`, `orbitOf`: a choice of orbit root for each index. Every
  orbit root is `orbitOf (idx o)` (`orbitOf_idx`), so sets indexed by orbit roots
  can be indexed by `g.J` (`setOf_orbit`).
* `sign_orbitOf`, `preSelects_orbitOf`: the selections of
  `EndoscopicTorus.endoPairs` and `prePairs` are `RootOrbit.Twist.endoSel` and `preSel`
  for the values `κ (N α^∨)`, computed with `short_iff` and `long_iff`.
* `endoPair_orbitOf`, `prePair_orbitOf`: the pairs are `(scale • Nα, q r α^∨)` and
  `(α_res, scale • Nα^∨)` in these coordinates.

## The two systems

* `endo_reduced`: `Reduced (T.endoPairs κ)`. This is `RootOrbit.Twist.exists_rootDatum`
  on the coinvariant torus, with `ι' = fromCoinv` (pullback along the norm map, injective
  by `norm_comp_injective`), `π = toCoinvX`, invariant by `twist_norm`, and the perfect
  pairing `isPerfPair_coinv`.
* `pre_reduced`: `Reduced (T.prePairs κ)`. This is
  `RootOrbit.Twist.exists_rootDatum_dual` on $U$, with `ι' = toTorusX` ($z \mapsto r\circ j\circ z$,
  injective by `j_comp_injective` and `r_injective`), `π = resChLin`, invariant by
  `resCh_twist`, and the perfect pairing `isPerfPair_Usc`. The dual root datum of `P`
  is reduced by `RootPairing.instFlipIsReduced`, since both lattices are reflexive.

In both cases the selection hypotheses are `endoSel_W`, `endoSel_hex`, `preSel_W` and
`preSel_hex` in `ℂˣ`, where `-1 ≠ 1` (`neg_one_ne_one_units`).

## The pre-endoscopic coroots

`preCoroots_eq`: `Prod.snd '' T.prePairs κ = T.preCoroots κ`. The inclusion `⊆` is
`EndoscopicTorus.prePair_mem`. For `⊇`, take a generator coming from the orbit root of
index `j`:

* $N\alpha^\vee$ with value `1`: if `S j ≠ 1`, index `j` is selected with scale `1`; if
  `S j = 1`, index `c j` is selected. It has `S = 2`, the same value (`value_c`) and the
  same coroot orbit sum (`nc_c`).
* $2N\alpha^\vee$ with value `-1` and type 2: index `j` is selected with scale `2`.
* $2N\alpha^\vee$ with value `-1` and type 3: `j` lies in the orbit of `c b` with
  `S b = 1`. Index `b` is selected with scale `2`, and has the same value and coroot
  orbit sum (`value_pow`, `nc_pow`).
