# Character separation modulo the adelic image

Module `Langlands.Stabilization.TwistedElliptic.SpecialSeparation`.

## Setting

Let `R` be a torus resolution of the stable group `I → G` (module
`Langlands.Stabilization.TwistedElliptic.AdelicCohomology`). Write

- `H⁰ab(𝔸_F, I\G)` for `R.AdelicH0` (adelic coefficients) and
  `H⁰ab(𝔸_F/F, I\G)` for `R.ClassH0` (adelic-class coefficients);
- `j : H⁰ab(𝔸_F, I\G) → H⁰ab(𝔸_F/F, I\G)` for `R.tori.projection.onH0`;
- `𝔇 = H⁰ab(𝔸_F/F, I\G) / j(H⁰ab(𝔸_F, I\G))` for `R.DefectGroup`
  (module `Langlands.Stabilization.TwistedElliptic.SpecialObstruction`);
- `𝔎₀` for `R.K₀`, the continuous characters of `H⁰ab(𝔸_F/F, I\G)` that are
  trivial on `j(H⁰ab(𝔸_F, I\G))` (module
  `Langlands.Stabilization.TwistedElliptic.SpecialBracket`).

The group `H⁰ab(𝔸_F/F, I\G)` carries `ThreeTori.classTopology`, the finest group
topology that makes the edge map from adelic points of the degree-zero torus,
`R.tori.classEdge = j ∘ R.tori.adelicEdge`, continuous (Kottwitz–Shelstad,
*Foundations of twisted endoscopy*, Appendix C.1).

`TorusResolution.Separation` is the conjunction of three conditions used in
Labesse, *Stable twisted trace formula: elliptic terms* (2004), V.3.1: `𝔇` is finite,
`𝔎₀` is finite, and an element of `H⁰ab(𝔸_F/F, I\G)` on which every character in
`𝔎₀` is trivial lies in `j(H⁰ab(𝔸_F, I\G))`.

## Main result

`TorusResolution.separation_iff_finite`: `R.Separation ↔ Finite R.DefectGroup`.

So, of the three conditions, the second follows from the first and the third holds
for every torus resolution. What remains is the finiteness of `𝔇`. By the exact
sequence of Labesse 2004 (p. 527), `𝔇` is the group `ker¹_ab(F, I\G)`, and its finiteness
is Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes* (2001),
Lemme 2.5. This file does not prove that finiteness.

## Proof

1. **Openness** (`isOpen_subgroup_of_range_le`). Let `f : A → B` be a homomorphism
   from a topological group to a commutative group, and let `H ≤ B` be a subgroup
   containing the image of `f`. Pull back the discrete topology of `B/H` along the
   quotient map. This gives a group topology on `B` (`isTopologicalGroup_induced`)
   in which `H` is open. The composite `A → B → B/H` is constant, so `f` is
   continuous for this topology. Since `GroupTopology.coinduced f` is the finest
   group topology making `f` continuous, it is finer, and `H` is open in it.
   Applied to `f = R.tori.classEdge` and `H = j(H⁰ab(𝔸_F, I\G))`, which contains
   the image of `classEdge = j ∘ adelicEdge`, this gives
   `TorusResolution.isOpen_projection_range`.

2. **Continuity** (`continuous_of_isOpen_le_ker`). A homomorphism of topological
   groups that is trivial on an open subgroup is continuous at `1`, hence continuous.
   So every homomorphism `𝔇 → U(1)`, composed with the quotient map, is an element
   of `𝔎₀` (`TorusResolution.ofDefect`). Conversely every element of `𝔎₀` factors
   through `𝔇` (`TorusResolution.toDefect`), and `toDefect` is injective.

3. **Separation** (`exists_hom_circle_ne_one`, `TorusResolution.mem_range_of_forall_K₀`).
   For a nontrivial element `x` of a commutative group `Q`, there is a homomorphism
   `Q → ℚ/ℤ` that does not vanish at `x`. This is Mathlib's
   `CharacterModule.exists_character_apply_ne_zero_of_ne_zero`, which rests on the
   injectivity of `ℚ/ℤ`. Composing with the embedding `ℚ/ℤ → ℝ/ℤ`
   ([`ratCircleToRealCircle`](../../HarmonicAnalysis/PadicUnitaryAdditiveCharacterExistsProof.md),
   injective by `ratCircleToRealCircle_injective`) and
   with `AddCircle.toCircle` gives a character `χ : Q → U(1)` with `χ(x) ≠ 1`. If
   `z ∉ j(H⁰ab(𝔸_F, I\G))`, its image in `𝔇` is nontrivial. Step 2 turns the
   resulting character of `𝔇` into an element of `𝔎₀` that is nontrivial at `z`.

4. **Finiteness** (`finite_circle_pow_eq_one`, `TorusResolution.finite_K₀`). If
   `𝔇` is finite of order `n`, every character of `𝔇` takes values in the `n`-th
   roots of unity in `U(1)`. That set is finite: it injects into
   `Polynomial.nthRootsFinset n 1` in `ℂ`. Through `toDefect`, `𝔎₀` injects into the
   finite set of functions from `𝔇` to the `n`-th roots of unity.

The equivalence follows: the forward direction is the first condition, and the
reverse direction combines steps 3 and 4.
