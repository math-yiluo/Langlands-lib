# Twisted orbits of roots and their folded reflections

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylOrbit`, namespace
`Langlands.Stabilization.TwistedElliptic.WeylFolding`.

The setting is that of `EndoscopicWeylFolding`: a split torus `i : T → G` with a root datum
`P`, an automorphism `Θ` of `T` compatible with an automorphism `ΘG` of `G`, and `Θ` acting on
characters by `χ ↦ Θ⁻¹ ≫ χ`. Let `α = P.root a0` with coroot `α^∨`, let `ℓ` be the minimal
period of `α` under `Θ`, and let `S = ∑_{m<ℓ} Θ^{-m}α` be its orbit sum.

## Integer lemmas

- `eq_zero_of_sum_eq_two`: let `g : ℕ → ℤ` with `g 0 = 2`, `g n ≤ 0` for `0 < n < ℓ`, and
  `∑_{n<ℓ} g n = 2`. Then `g n = 0` for `0 < n < ℓ`.
- `exists_eq_neg_one_of_sum_eq_one`: if instead the sum is `1`, exactly one `g m` with
  `0 < m < ℓ` is nonzero, and it equals `-1`.

## Orbits of roots

- `latticePairing_iterate_add`: `⟨Θ^{-(a+d)}χ, ν Θ^a⟩ = ⟨Θ^{-d}χ, ν⟩`.
- `pairing_eq_latticePairing`: the pairing of `P` is the character pairing.
- `latticePairing_iterate_nonpos`: assume every orbit sum of a root pairs nontrivially with
  some cocharacter. Then `⟨Θ^{-n}α, α^∨⟩ ≤ 0` for `0 < n < ℓ`. Suppose the pairing were
  positive. Then `Θ^{-n}α ≠ α` and `Θ^{-n}α` is a root, so `Θ^{-n}α - α` is a root by the
  root-string lemma (`RootPairing.root_sub_root_mem_of_pairingIn_pos`). Its orbit sum over a
  full period of `α` vanishes, and by `sum_range_mul` it is a positive multiple of the orbit
  sum of that root. So that orbit sum pairs to zero with every cocharacter, a contradiction.
- `exists_fold_one`: if `⟨Θ^{-d}α, α^∨⟩ = 0` for `0 < d < ℓ`, the roots of the orbit are
  orthogonal. The product of their reflections is realized by a normalizing point through
  `σ = 1 - ∑_{m<ℓ} Θ^{-m}α ≫ α^∨ Θ^m`, which commutes with `Θ` (`comp_sum_orbit`).
- `exists_fold_two`: let `ℓ = 2m`, `⟨Θ^{-m}α, α^∨⟩ = -1`, and the other proper iterates
  orthogonal to `α^∨`. Then `α` and `Θ^{-m}α` span a system of type `A₂`, and
  `β = α + Θ^{-m}α` is a root with coroot `α^∨ + α^∨Θ^m`: it is the image of `Θ^{-m}α` under
  the reflection in `α`. The roots `Θ^{-k}β`, `k < m`, are orthogonal. The product of their reflections
  is realized by a normalizing point whose automorphism commutes with `Θ`.
- `exists_fold`: let `s ∈ {1, 2}` with `s · ⟨S, α^∨⟩ = 2`, and assume orbit sums pair
  nontrivially as above. Then some point normalizes `i` through `σ` commuting with `Θ`, and
  for every `N` with `Θ ≫ N = N`,
  `σ ≫ N = N - (s • S) ≫ α^∨ ≫ N`.
  By `latticePairing_iterate_nonpos` and the integer lemmas, `s = 1` forces the orthogonal
  case and `s = 2` forces the case `ℓ = 2m` with a single pairing `-1`. Otherwise
  `⟨α, (Θ^{-m}α)^∨⟩` would be `0` while `⟨Θ^{-m}α, α^∨⟩ = -1`, which is impossible for a root
  pairing (`RootPairing.pairing_eq_zero_iff'`). In both cases `σ ≫ N` is computed with
  `iterate_comp_of_comp_eq`.
