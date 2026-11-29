# Products of local operators over finitely many places

The module works in the setting of `LocalTrace.localProd`: an action `π` of a group `A` by
norm-preserving operators on a complex Hilbert space `E`, homomorphisms `ι p : Gv p → A` from
second countable topological groups with Haar measures, with continuous orbit maps
`y ↦ π (ι p y) x`, smooth representations `ρ p` of `Gv p` on `V p` whose occurrences in `E`
separate operators (`OccurrencesSeparate`), and, for a list `l` of places, the product
`localProd l z = ∏_{p ∈ l} Y_p (z p)` (in the order of the list) of the local operators of
endomorphisms `z p` of `V p`. Every statement below assumes that the `z p` (and `z' p`, `e p`)
are Hecke operators (`IsHeckeOperator`) for `p ∈ l`. Every statement except
`localProd_commute_of_commute` assumes that `π (ι p g)` and `π (ι q h)` commute for `p ≠ q`.

## Commutation and permutation

`localProd_commute_of_commute`: a bounded operator `X` commuting with `π (ι p g)` for all
`p ∈ l` and all `g` commutes with `localProd l z`. This is the one-place statement
`localOperator_commute` applied factor by factor (induction on `l`).

`act_comp_localProd`: for a place `p ∉ l`, every `π (ι p g)` commutes with `localProd l z`,
since it commutes with the actions at all places of `l`.

`localProd_perm`: if `l` has no repetitions and `l'` is a permutation of `l`, then
`localProd l z = localProd l' z`. The factors at distinct places pairwise commute
(`localOperator_commute_of_ne`), so the ordered product does not depend on the order
(`List.Perm.prod_eq'`).

## Multiplicativity

`localProd_comp_localProd`: for `l` without repetitions,
`localProd l z ∘ localProd l z' = localProd l (z * z')`, where `(z * z') p = z p ∘ z' p`.
Induction on `l`: for `l = p :: l'` the factor `Y_p (z' p)` is moved past `localProd l' z`
(`localOperator_comp_localProd`, as `p ∉ l'`) and combined with `Y_p (z p)` by
multiplicativity at one place (`localOperator_mul`).

## Sandwich

`localProd_sandwich`. Let `l` have no repetitions, let `e p = ψ p ⊗ u p` (`v ↦ ψ p (v) · u p`)
be Hecke endomorphisms for `p ∈ l`, and let `y p ∈ Gv p`. Then

`localProd l e ∘ (∏_{p ∈ l} π (ι p (y p))) ∘ localProd l e =
  (∏_{p ∈ l} ψ p (ρ p (y p) (u p))) · localProd l e`.

Induction on `l`. For `l = p :: l'` write `X = Y_p (e p)`, `L = localProd l' e` and
`Pr = ∏_{q ∈ l'} π (ι q (y q))`. The operator `L` commutes with `π (ι p (y p))` and with `X`,
and `Pr` commutes with `X` (the actions at places of `l'` commute with the action at `p`).
Rearranging,

`X L π(ι p (y p)) Pr X L = (X π(ι p (y p)) X) (L Pr L)`,

and the one-place sandwich `X π(ι p (y p)) X = ψ p (ρ p (y p) (u p)) · X`
(`localOperator_sandwich`) together with the induction hypothesis gives the claim.

## Nonvanishing

`localProd_comp_ne_zero`. Assume moreover that the groups `Gv p` are locally profinite (Hausdorff,
locally compact and totally disconnected), that the `ρ p` are irreducible and admissible, and
that `e p = ψ p ⊗ u p` satisfies `IsSmoothFiniteRank` with `ψ p (u p) = 1` for every `p`. If `l` has
no repetitions and `X ≠ 0` commutes with `π (ι p g)` for all `p ∈ l`, then
`localProd l e ∘ X ≠ 0`.

Induction on `l`. For `l = p :: l'`, the operator `localProd l' e ∘ X` is nonzero by the
induction hypothesis and commutes with every `π (ι p g)` (by `act_comp_localProd`, as `p ∉ l'`,
and the hypothesis on `X`). The one-place statement `eq_zero_of_localOperator_comp_eq_zero`
(a nonzero operator commuting with the action at `p` is not annihilated by `Y_p (e p)`) shows
that `Y_p (e p) ∘ localProd l' e ∘ X ≠ 0`.
