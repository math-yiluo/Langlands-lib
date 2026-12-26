# The twisted root datum of an admissible torus

`Geom T` collects the output of `EndoscopicRootsGeometry` and `EndoscopicRootsBorel`:
the geometric root datum `P`, the permutation `σ`, and the regular cocharacter `ν`.
`nonempty_geom` says such data exist. `Geom.twist` is the corresponding
`RootOrbit.Twist`, with `θ = twistCh` (pullback by the inverse twist on characters)
and `θ' = twistX` (composition with the twist on cocharacters). The pairing is
preserved by `latticePairing_congr`.

## Roots and indices

`Geom.idx a` is the index of `a : T.Root` in `P`: `root (idx a) = a.α` and
`coroot (idx a) = r ∘ a.dual`. By `r_injective` a root is determined by its index
(`root_eq_of_idx`). In characteristic zero every index comes from a root
(`exists_root`, from `exists_coroot_lift`). Under this dictionary:

* `period_eq`: `a.period` is the orbit length `per (idx a)`
  (`minimalPeriod_of_semiconj`).
* `rootSum_eq`: `a.rootSum = N (idx a)`.
* `corootSum_r`: $r \circ$ `a.corootSum` `= Nc (idx a)`, using `r_twist_geom` (the
  geometric form of `r_twist`).
* `corootSum_twist`, `twist_N`: both orbit sums are fixed by the twists, so
  `exists_norms` gives the factorizations of `Root.Norms` via `exists_norm_factor` and
  `exists_j_factor`. `Root.norms_unique` gives their uniqueness.

## Restricted roots

`resCh χ` is $\chi\circ r\circ j$ on $U$. It is additive and invariant under the
twist (`resCh_twist`, from `r_twist` and `j_twist`), and pairs with a cocharacter
$z$ of $U$ as $\chi$ pairs with $r\circ j\circ z$ (`pairing_resCh`). So equal
restrictions give equal pairings with all coroot orbit sums (`pairing_Nc`), and
`resCh (c j) = 2 resCh j` when `S j = 1` (`resCh_c`). With `orbit_of_forall_two`:

* `short_iff`: `a.Short ↔ S (idx a) = 1` (type 2);
* `long_iff`: `a.Long ↔ long (idx a)` (type 3).
