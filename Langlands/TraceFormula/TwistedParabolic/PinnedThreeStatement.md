# Twisted standard parabolics, signs and cutoffs on pinned GL₃

This module states checks of the interfaces of [Based](Based.md) and [Cutoff](Cutoff.md) on split GL₃ with a pinned involution, over an arbitrary field $F$. They cover the θ-stable standard parabolics, the exchange of the two simple roots, the orbit index, the signs $(-1)^{\dim \mathfrak a_{\tilde P}^{\tilde G}}$ and the strict dual cone cutoff `tauHat`. The module states these facts and does not prove them.

`PinnedThreeStatement` takes `GeneralLinear.groupScheme (Fin 3)` with the diagonal torus, `upperCocharacter F 3`, $a=e_0-e_1$ and $b=e_1-e_2$. It quantifies over every automorphism `e` satisfying `Endoscopy.Truncation.IsPinned`. This is the split pinned involution $x\mapsto J\,{}^t x^{-1}J^{-1}$ of Arthur, Gelbart, Ichino, Kaletha, Moeglin and Shin (AGIKMS) §1.4, with $J$ antidiagonal with alternating signs. The Library constructs one as `Endoscopy.Truncation.pinnedIso` (`isPinned_pinnedIso`). The statement asserts:

* `simpleRelativeRoots i ν = {a, b}` and `a ≠ b`;
* `FixesPair i ν e`, and a `BasedAction i ν e` exists;
* for `J ⊆ Δ`, `Preserves e (standardParabolic i ν J)` holds exactly for `J = ∅` and `J = Δ`. These are the $\theta$-stable standard parabolics;
* the two maximal standard parabolics are exchanged: `(standardParabolic i ν {b}).comap e.hom = standardParabolic i ν {a}`, and symmetrically;
* `standardParabolic i ν Δ = ⊤`;
* for the identity permutation there are two orbits and `exponent 1 ∅ = 2`. This is the untwisted sign $+1$ of the minimal parabolic;
* for every `β : BasedAction i ν e`:
  * `characterLattice.congr β.torus` sends `a` to `b` and `b` to `a`, so `β.perm ≠ 1`;
  * there is exactly one orbit, every index is `∅` or `Set.univ`, `roots β.perm ∅ = ∅` and `roots β.perm Set.univ = Δ`;
  * `exponent` is `1` at `∅` and `0` at `Set.univ`, so the sign of the minimal parabolic becomes `-1`;
  * `tauHat hG hi D β.perm ∅ v` is `1` exactly when $\varpi_a(v)+\varpi_b(v)>0$, where $\varpi$ is `ArthurRelative.weight hG hi ν D Δ`. The orbit weight is the mean $\tfrac12(\varpi_a+\varpi_b)$. Also `tauHat hG hi D β.perm Set.univ v = 1`.

On the diagonal torus the involution is $\mathrm{diag}(t_0,t_1,t_2)\mapsto\mathrm{diag}(t_2^{-1},t_1^{-1},t_0^{-1})$. Pulling back along it sends $t_0/t_1$ to $t_1/t_2$. This is `Endoscopy.Truncation.reverseCharacter_simpleRootCharacter` on the simple roots ($a\mapsto a$`.rev`). The block reversal of standard parabolics is `Endoscopy.Truncation.ReversesBlocks`, which `IsPinned.reversesBlocks` derives from `IsPinned`.

## Sources

The twisted standard parabolics, the orbit index and the cutoff follow the rational class sum of Labesse–Waldspurger, `labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex` SHA-256 `05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, ch. 2 lines 4495–4576 and ch. 3 lines 5643–5665, as in [CutoffStatement](CutoffStatement.md). This case is a direct computation from those definitions and is not quoted from a source.
