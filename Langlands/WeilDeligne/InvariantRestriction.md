# Restriction of Weil–Deligne pairs along character-preserving endomorphisms

Let `G` be a group, `K` a field and `ν : G →* Kˣ` a character. A Weil–Deligne pair
for `ν` (the Library's `WeilDeligneRepresentation K G ν`) is a finite-dimensional
representation `ρ` of `G` with a nilpotent endomorphism `N` satisfying the covariance
`ρ(g) N ρ(g)⁻¹ = ν(g) N`. This module records how such pairs behave under precomposition
with an endomorphism `α : G →* G` that leaves the character unchanged,
`ν (α g) = ν g` for all `g`. These are elementary constructions. They are used to
transport block decompositions of L-parameters along automorphisms of a Weil group that
preserve the norm character.

## Contents

- `restrictInvariant α hα A` is the pair with action `g ↦ ρ_A(α g)` and the same
  monodromy. The covariance identity for `A` at `α g`, rewritten with `α (g⁻¹) = (α g)⁻¹`
  and `ν (α g) = ν g`, is the covariance identity at `g`.
- `restrictInvariantEquiv α hα e` restricts an equivalence `e : A ≃ B` of pairs. It has
  the same underlying linear isomorphism, and the intertwining property at `g` is that
  of `e` at `α g`.
- `Special.action_eq_of_eq` says that the coordinate representation `Sp(m)` of the
  Library's `Special.action ν m` depends on `g` only through `ν g`. This holds because
  `Sp(m)` acts diagonally by powers of `ν g`.
- `blockRestrictInvariantEquiv α hα B m` identifies the special block
  `B∘α ⊗ Sp(m)` with the restriction of `B ⊗ Sp(m)` by the identity linear map. The
  two actions at `g` are `B(α g) ⊗ Sp(m)(g)` and `B(α g) ⊗ Sp(m)(α g)`, and these agree
  by `Special.action_eq_of_eq`.
- `directSumRestrictInvariantEquiv α hα X` identifies `⊕_i (X_i ∘ α)` with
  `(⊕_i X_i) ∘ α`, again by the identity linear map.
- `directSumBlockRestrictInvariantEquiv α hα B m` composes the last two:
  `⊕_i (B_i∘α ⊗ Sp(m_i)) ≃ (⊕_i B_i ⊗ Sp(m_i)) ∘ α`.
