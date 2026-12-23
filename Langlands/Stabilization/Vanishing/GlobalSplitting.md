# Splitting and rearrangement for a missing Levi

`GlobalSplittingStatement` is the common part of the two arguments in
Arthur, *A stable trace formula I. General expansions*, §9 pp. 115–119 and
128–129. Its input `B` is a family of inductively defined stable forms
with canonical transfer from the inner form. Its conclusions give

* support of the recursively computed coefficients on the isomorphisms
  of real Levi spaces on p. 116,
* the expansion in (9.2) at each ambient parameter, on every extended test,
* a finite enlargement of the elliptic support that works simultaneously
  for all the contributing tuples, with rearrangement and cancellation.

In the third assertion, each inner sum is over a union of orbits of (9.3),
with each marked point counted once. `Cancels` includes the shift on
representatives, the closure condition and vanishing for all indices and
tests. `RelevantTuplesStatement` supplies the fibrewise calculation,
including the treatment of irrelevant data. The enlargement allows
individual split terms to be nonzero outside the original support.

## Local hypotheses

`StableSplitting` specifies the following external data for the chosen
family of forms. The analytic inputs concern product tests with a separate
factor at each place. `order` fixes as many binary refinements as are
needed to separate the places, including zero for one place.

1. Take finite sets of partial tuples and the successive pairs of Levis
   in the two-block formula, peeling off one place at a time. The
   coefficients, maps on real spaces and one-step support are supplied in
   `chain` as in `IteratedSplitting`. `coordinates` identifies the last
   diagonal with the one for `tuple`. Realization of these real and dual
   spaces by the indicated Levis is input.
2. `partialValue` is the product of the already evaluated factors and the
   remaining stable weighted form. `start` identifies its initial value
   with the weighted summand, using the convention on p. 115 from [A13],
   Corollary 7.2 and its variant for the auxiliary extension. `split` is
   the two-block equation at each step. It is required for every relevant
   marked parameter, including the zero initial value outside elliptic
   support. `finish` identifies the last values with products of the local
   forms. The order, partial indices and values are supplied together.
   The equations record precisely the numerical consequences used here.
3. `rows` chooses the auxiliary embeddings for the projected Levi data
   independently of the ambient point in the fibre, as on pp. 116–117.
   `descent` identifies the product with evaluation of the specified
   distribution on the modified constant term. This includes compatibility
   of the local normalizations, central extensions and changes of embedding.
   The distribution may depend on the projected tuple and stable index.
   The dependence on the ambient point inside a fibre goes through transfer.
4. `continuous` is a supplied subspace of the test dual. The analytic input
   is membership of the summands and descended terms, and uniqueness there
   from product values (`determines`). For continuous distributions this is
   the density input behind the reduction on p. 115. Joint smooth tests at
   infinity need no assertion of algebraic spanning by separated tensors.

For regular geometric splitting the source is [A13], *On the transfer of
distributions: weighted orbital integrals*, §6, (6.1), Theorem 6.1(b),
(6.3), with the induction of §5. This uses Assumption 5.1, including
well-definedness of the local constructions and Conjecture 3.3(b) outside
$V_0$. The conditions there on $V_0$ concern quasi-split triplets, elliptic
satellites and equality of embedded centres. One may use $V_0=\varnothing$
if the conjectural input holds at every place. The two blocks must have
closed absolute-value images in the sense of §6. Keeping an archimedean
place in the remaining block and separating single places suffices in the
number field setting. The singular version uses the splitting and descent
of [A14] cited on pp. 87 and 116. The spectral version uses its own
induction and the parallel formulas of [A15] cited on pp. 88–89 and 129.
These references specify how to supply the equations. The hypotheses here
are the equations themselves, with no derivation of those local theorems
or their induction hypotheses.
