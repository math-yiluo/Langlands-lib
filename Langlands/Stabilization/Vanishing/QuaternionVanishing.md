# Global vanishing for the diagonal torus of `GL₂` and `GL₁(D)`

Source: J. Arthur, *A stable trace formula I. General expansions*, §9: Theorem 9.1 and
Corollary 9.4 (pp. 114–129), the splitting (9.2) and the support of the coefficient
`e_R^{G*}(L)` (pp. 115–118). The example of the diagonal torus of `GL₂` and `GL₁(D)` is not
in Arthur's text; it is the case of inner twists of `GL(n)` behind the global vanishing
property [A2, Theorem 14.2] that Arthur cites on p. 114. This module states the
specialization of Theorem 9.1 to that example and the support argument for it. It contains
statements only and does not prove them.

## The example

Let `F` be a number field and `D` (`Dq` in Lean) a central division algebra over `F` of
dimension four, given with a basis `b : Module.Basis (Fin 4) F Dq`; that `D` is a division
algebra is the hypothesis `∀ x ≠ 0, IsUnit x`. Let `S : Setting F` be a global setting of §9
whose global K-group `S.G` has every component isomorphic to the unit group scheme
`GL₁(D)` (`UnitsComponents`, from `Langlands.Stabilization.Vanishing.DivisionLevi`), and let
`e` identify the quasi-split component `S.twist.star.G` with `GL₂`. The Levi `R` of §9 is the
diagonal torus `diagonalLevi S.twist.toQuasiSplitTwist e` of `GL₂`.

`IsDivisionAt F D v` says that `F_v ⊗_F D` is a division algebra. For a quaternion algebra
`F_v ⊗ D` is either a division algebra or isomorphic to `M₂(F_v)`, so these are the places
at which `D` ramifies.

## `QuaternionVanishingStatement`

The hypotheses fix the data named in the example:

* trivial central data: `Z.Z` is the trivial group scheme (`IsIso Z.Z.toGrp.X.hom`, its
  structure morphism to `Spec F` is an isomorphism) and `ζ` is the trivial character;
* `V` contains every archimedean place (`Sum.inl w` for each infinite place `w`) and every
  place at which `D` ramifies; the instance `[Nonempty ↥V]` asked by Theorem 9.1 follows
  from the first condition;
* the Levi datum `D : LeviDatum ζ V r` over the diagonal torus has the identity datum as
  fixed endoscopic datum: `Setting.Datum.IsPrincipal D.datum`, that is, its group `𝒢'` is
  the whole L-group of `R` (the datum `(R, ᴸR, 1)`);
* `J`, `T`, `C`, `P` and `H` are arbitrary source tests, geometric tests, `z`-cover, marking
  and global tests, as in `GlobalVanishingStatement`.

The conclusion produces the two hypotheses of Theorem 9.1 and its conclusion:
`¬ S.G.toMultipleGroup.IsQuasiSplit` (no component of `G` is quasi-split, Arthur's
`ε(G) = 0`), `¬ ComesFrom S.twist r` (the diagonal torus does not come from `G` in the sense
of Corollary 4.2), and `GlobalVanishingStatement r inner missing H`, the vanishing of every
geometric form (9.1) and every spectral form (9.15) for every stable induction with a stable
splitting.

Theorem 9.1 holds for any central data, any admissible `V` and any fixed datum `R'`; the
hypotheses on `Z`, `ζ`, `V` and `D.datum` only single out the example and are not used to
reach the conclusion.

## `QuaternionSupportStatement`

This is the support argument by which, in this example, the local transfers already kill
every term of the splitting (9.2), so that the cancellation of Lemma 9.3 is not needed.

On the stable splitting `L` of a stable induction `B` (`StableSplitting`, module
`GlobalSplitting`), each tuple `L.tuple i` carries a real space `E` with subspaces `U ⊆ W j`
modelling the duals of `a_R`, `a_G` and `a_{L_j}` for the intermediate Levis
`L_j = (L.tuple i).levi j`, `j ∈ V`, and its splitting coefficient is
`L.chain.weight i`. The relation of these spaces to the actual Levis is not realized in the
Library structures, so the statement assumes it for every tuple with nonzero coefficient:

* `finrank ℝ (E ⧸ U) = 1`: the space `a_R^G` of the diagonal torus in `GL₂` is a line;
* `W j = ⊤ → IsIso (levi j).sub`: if `a_{L_j} = a_R` then `L_j` is `R` itself.

The arithmetic input is that `D` ramifies at two distinct places `v₁ ≠ v₂`; by the
Albert–Brauer–Hasse–Noether theorem and the reciprocity law for the Hasse invariants the
ramification set of a quaternion division algebra over a number field is nonempty of even
cardinality. `V` contains both places.

The conclusion: every term `L.term i a x` of a tuple with nonzero coefficient vanishes, and
every summand `B.summand a x f` of (9.1) or (9.15) vanishes.

The argument it records: a tuple with nonzero coefficient is active (first part of
`GlobalSplittingStatement`), so `E ⧸ U` maps onto `∏ⱼ E ⧸ W j`; as `E ⧸ U` is a line, at
most one `W j` is proper. One of the two ramified places therefore carries `L_j = R`. At
that place the local Levi of every projected fibre is the base change of `R`, a commutative
group, and by the local part of `QuaternionLeviStatement` it does not come from
`GL₁(F_v ⊗ D)`; the fibre has no local Levi correspondence and its transferred terms are
zero. The expansion of each summand in the second part of `GlobalSplittingStatement` then
has only zero terms.
