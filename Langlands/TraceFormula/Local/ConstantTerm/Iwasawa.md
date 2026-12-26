# The measure on `U × K` deduced from the Iwasawa integration formula

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, §I.3.1, printed
p. 56, fix a Levi space `M̃` of `G̃`, a parabolic space `P̃` with Levi component `M̃`, a maximal
compact subgroup `K` of `G(F)` in good position relative to `M`, and Haar measures on `G(F)` and
`M(F)`. They write `U` for the unipotent radical of `P` and continue: "On en déduit une mesure sur
`U(F) × K` de sorte que l'égalité suivante soit vérifiée
`∫_{G(F)} f(g) dg = ∫_{M(F) × U(F) × K} f(muk) dk du dm` pour toute `f ∈ C_c^∞(G(F))`." This
measure enters the definition of the constant term `f_{M̃,ω}` on the same page.

This module states, for an abstract topological group, that the measure is well defined: there is
exactly one product of Haar measures on `U` and `K` for which the formula holds, and it scales by
`a / b` when the Haar measures on `G` and `M` are multiplied by `a` and `b`. The module contains
the statement and the definitions it uses; it does not prove the statement.

## The chart

`IwasawaChart G M` packages the data of the situation above at the level of topological groups:

- `i : M →ₜ* G`, a continuous homomorphism, standing for the inclusion `M(F) → G(F)`;
- a closed subgroup `U` (field `closed`) and a compact subgroup `K` (field `compact`) of `G`;
- `normal`: `i(m) u i(m)⁻¹ ∈ U` for `m ∈ M` and `u ∈ U`, so that `P = i(M) U` is a subgroup;
- `levi`: the map `M × U → G`, `(m, u) ↦ i(m) u`, is a closed embedding (the Levi decomposition
  `P(F) = M(F) ⋉ U(F)`, with `P(F)` closed in `G(F)`);
- `factor`: every `g ∈ G` is `i(m) u k` with `u ∈ U` and `k ∈ K` (the Iwasawa decomposition
  `G(F) = P(F) K`, which holds when `K` is in good position relative to `M`).

`iwasawaMap` is `(m, (u, k)) ↦ i(m) u k` on `M × (U × K)`. The instances `compactSpaceK` and
`locallyCompactSpaceU` record that `K` is compact and that `U` is locally compact when `G` is.

## The integration formula and the measure

- `IsIwasawaMeasure dg dm ν` says `dg = (dm × ν).map iwasawaMap`, an equality of measures on `G`.
  For Radon measures on a locally compact second countable group this is equivalent to the
  displayed formula for all compactly supported continuous `f`, and, for the groups of points of
  a reductive group over a local field, to the formula for all `f ∈ C_c^∞(G(F))`, since these
  functions determine a Radon measure.
- `IsProductHaar ν` says `ν = du × dk` for a left Haar measure `du` on `U` and a Haar measure `dk`
  on `K`.
- `radicalMeasure dg dm` is a product of Haar measures satisfying `IsIwasawaMeasure dg dm`, chosen
  by `Classical.choose` when one exists, and `0` otherwise. By the uniqueness clause of the
  statement below, the choice does not matter.

The restriction to products of Haar measures is needed for uniqueness. The map
`(m, u, k) ↦ i(m) u k` is not injective when `P ∩ K` is nontrivial, so many measures on `U × K`
have the same image. Mœglin–Waldspurger do not spell out which measure on `U(F) × K` they mean;
the product `du dk` written in their formula is the natural reading.

## The statement

`IwasawaMeasureStatement` quantifies over Hausdorff, locally compact, second countable topological
groups `G` and `M` with their Borel σ-algebras, an `IwasawaChart G M`, and left Haar measures `dg`
on `G` and `dm` on `M`. It asserts:

1. existence: `radicalMeasure dg dm` is a product of Haar measures and satisfies the integration
   formula;
2. uniqueness: every product of Haar measures `ν` satisfying the formula equals
   `radicalMeasure dg dm`;
3. scaling: for nonzero `a b : ℝ≥0`,
   `radicalMeasure (a • dg) (b • dm) = (a / b) • radicalMeasure dg dm`.

The scaling law is what makes the constant term canonical as a map
`I(G̃(F), ω) ⊗ Mes(G(F)) → I(M̃(F), ω) ⊗ Mes(M(F))` (Mœglin–Waldspurger, §I.3.1, printed p. 57).

## Provenance

The measure and the formula are Mœglin–Waldspurger's, §I.3.1, printed p. 56. The abstract chart,
the product-of-Haar normalization and the existence, uniqueness and scaling assertions are the
standard facts that justify their phrase "on en déduit une mesure". Existence follows from the
formula `dg = c · (dp × dk).map (p, k ↦ p k)` for a closed subgroup `P` and a compact subgroup `K`
with `G = P K`, combined with the identification of a left Haar measure on `P = M ⋉ U` with
`dm × du`; uniqueness and scaling follow from the uniqueness of Haar measures. These are internal
formulations; the source states only the formula.
