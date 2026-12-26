# Faithfulness of the twist-fixed Weyl action on the quotient torus

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFaithful`, namespace
`Langlands.Stabilization.TwistedElliptic`.

Notation as in `EndoscopicWeylProof`: `k̄`, `G`, `T̄ = geometric T.R.T`, `j = T.geomT`,
`θ = T.geomTwist` and `N = geomTorusMap T.norm`.

## Main result

`EndoscopicTorus.carries_refl_iff (hT : T.Geometric) (hO : T.OrbitProperties) (x) :
T.Carries T x (.refl _) ↔ x ∈ T.incl.range`. A geometric point carries the torus to itself
with trivial action on the quotient torus if and only if it is a geometric point of the torus.
This is the faithfulness clause of `EndoscopicTorus.WeylProperties`.

## Auxiliary results

- `WeylFolding.latticePairing_comp`: `⟨χ, ν ≫ τ⟩ = ⟨τ ≫ χ, ν⟩`.
- `WeylFolding.comp_iterate_comm`: an automorphism `τ` commuting with `Θ` commutes with the
  iterates `χ ↦ Θ⁻¹ ≫ χ` on characters.
- `WeylFolding.iterate_mem_and_pos_iff`: if `Θ` preserves a set `R` of characters and the sign
  of their pairings with `ν`, so do its iterates.
- `WeylFolding.pos_of_comp_orbitSum`, the sign lemma. In the same situation, let `τ` commute
  with `Θ`, map `α ∈ R` into `R`, and fix a sum `∑_{i<p} Θ^{-i} α` with `p > 0`. If
  `⟨α, ν⟩ > 0`, then `⟨τ ≫ α, ν⟩ > 0`. Every summand `Θ^{-i} α` pairs positively with `ν`, so
  the orbit sum does too. If `⟨τ ≫ α, ν⟩ ≤ 0`, then every summand
  `τ ≫ Θ^{-i} α = Θ^{-i}(τ ≫ α)` of the transported sum pairs nonpositively, and the
  transported sum equals the original one, a contradiction.
- `WeylPoints.hom_ext_atGeom`: homomorphisms between base-changed split tori agree when they
  agree on geometric points. The source is smooth, hence reduced; the target is affine; then
  `hom_ext_rationalPoints` applies.
- `Carries.comm_twist` and `Carries.comp_norm`: if `x` carries the torus to itself trivially
  and normalizes `j` through `σ`, then `σ ≫ θ = θ ≫ σ` and `σ ≫ N = N`. The first holds
  because the conjugate of a twisted point is the twist of the conjugate (injectivity of
  `T.incl`). The second follows from `Carries.apply_conorm`. Both are then promoted from
  points by `hom_ext_atGeom`.
- `exists_root_of_mem_roots`: every root of `j` is the root `a.α` of some `T.Root`. This uses
  `rootDatumExistence` and the first clause of `T.OrbitProperties`.
- `Root.comp_rootSum`: an automorphism `τ` with `τ ≫ N = N` fixes every orbit sum
  `a.rootSum`, because the orbit sum factors through `N` (`Root.Norms`).
- `pos_comp_of_pos`: the sign lemma for the roots of `j`, with orbit sums of positive period
  (second clause of `T.OrbitProperties`).
- `exists_borel`: there is a Borel subgroup `b` containing `j` that represents
  `P(ν ≫ j)` for a regular cocharacter `ν`, and `θ` preserves the positivity of roots on
  `ν`. The pair is the geometric Borel pair `P'` preserved by the twist, from `T.admissible`.
  Its torus has the same range as `j`, so `j` factors through `b`, and the third clause of
  `regularCocharacterBorel` provides `ν`. The action at `1` is the twist (`innerIso_one_hom`).
  By `range_comp_iso_eq_parabolic`, preservation of `b` gives `P((ν ≫ θ) ≫ j) = P(ν ≫ j)`.
  The second clause of `regularCocharacterBorel` turns this into equality of signs.
- `Carries.innerIso_range_eq`: conjugation by such an `x` fixes the range of `b`. Here
  `P(ν ≫ j)` is carried to `P((ν ≫ σ) ≫ j)`. The sign lemma for `σ` and for `σ⁻¹` shows that
  `ν` and `ν ≫ σ` give the same signs, and the roots are preserved by `σ`
  (`weylAction_mem_roots_iff`, `inv_comp_mem_roots_iff`).
- `Carries.mem_centralizerPoints`: the third clause of `weylBorelSimplyTransitive` then puts
  `x` in the centralizer points of `j`.
- `carries_refl_of_mem_range`: points of the commutative torus act trivially.

The main result follows from `WeylRegularCentralizer.mem_range_of_isNormalizingPoint_refl`:
a point normalizing a maximal torus through the identity lies in the torus. The maximality of
`j` comes from `maximalTorusBaseChange`.
