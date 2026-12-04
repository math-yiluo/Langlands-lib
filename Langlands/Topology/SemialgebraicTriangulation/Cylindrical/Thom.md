# Thom's lemma on relaxed sign conditions of the derivatives of a real polynomial

Module `Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Thom`. It proves the part of
Thom's lemma used to extend root sections to the closure of a base set: for a real polynomial
`f` and prescribed signs `σ k` of its derivatives, the set where every derivative `f^(k)`
satisfies the relaxed sign condition `σ k` is order-connected. Source: M. Coste, *An
introduction to semialgebraic geometry*, Proposition 3.2 (Thom's lemma, printed p. 43), the
statement on the sets obtained by relaxing the strict inequalities, for the family of all
derivatives of one polynomial.

## Definitions

- `RelSign σ v`: the relaxed sign condition `sign v ∈ σ̄` of Coste, where `0̄ = {0}`,
  `1̄ = {0, 1}`, `(-1)̄ = {0, -1}`; written as `(0 ≤ σ → 0 ≤ v) ∧ (σ ≤ 0 → v ≤ 0)`.
- `thomSet f σ`: the set of `t : ℝ` with `RelSign (σ k) ((derivative^[k] f).eval t)` for every
  `k : ℕ`. The condition is imposed on all derivatives; those of order above `deg f` are zero and
  satisfy every relaxed condition.

## Results

- `relSign_of_sign_eq`: `sign v = σ` implies `RelSign σ v`; `relSign_zero_iff`: `RelSign 0 v`
  means `v = 0`; `RelSign.of_le_of_le`: a value between two values satisfying `RelSign σ` satisfies
  it too; `isClosed_relSign`: `{v | RelSign σ v}` is closed.
- `mem_thomSet_iff`: `t ∈ thomSet f σ` if and only if `RelSign (σ 0) (f.eval t)` and
  `t ∈ thomSet f' (fun k => σ (k + 1))`; `thomSet_zero`: the set is everything for `f = 0`.
- `ordConnected_thomSet_of_derivative`: if `S = thomSet f' (σ ∘ succ)` is order-connected, so is
  `thomSet f σ`. On the convex set `S` the derivative of `f` satisfies the relaxed sign condition
  `σ 1`, so `f` is monotone or antitone on `S` (`monotoneOn_of_deriv_nonneg`,
  `antitoneOn_of_deriv_nonpos`); then a point between two points of `thomSet f σ` lies in `S`,
  and the value of `f` there lies between two values satisfying `RelSign (σ 0)`.
- `ordConnected_thomSet` (Thom's lemma): `thomSet f σ` is order-connected for every `f` and `σ`.
  Induction on a bound `d` for `deg f`: the derivative has smaller degree, and for `deg f = 0`
  the derivative is `0`, whose set is `univ`. This is Coste's induction, run on the list of
  derivatives from the top.
- `thomSet_subsingleton`: if `f ≠ 0` and `σ 0 = 0`, then `thomSet f σ` has at most one point:
  it is order-connected and contained in the finite set of roots of `f`, and a nondegenerate
  interval is infinite.
