# Finite frontier stratifications by Noetherian induction

`Langlands.Topology.frontierStratification` proves the full
[`FrontierStratificationStatement`](FrontierStratification.md). The construction
uses Noetherianity only for the existence of a stratification. The results about
unions and labels apply to every `FrontierStratification`.

## Choosing one stratum

Let $Y$ be a nonempty closed subset of $X$. Among the open sets $U$ that meet
$Y$, `goodOpenPiece` chooses one for which $Z=\overline{Y\cap U}$ is minimal
under inclusion. This uses `exists_minimalFor_of_wellFoundedLT` with values in
`TopologicalSpace.Closeds X`. Every nonempty relatively open part of $Y\cap U$
has the same closure by minimality. By
`isPreirreducible_iff_subset_closure_inter_open`, this makes $Y\cap U$
irreducible, and so is $Z$.

Apply `HoldsOnGenericPieces P` to $Z$ and let $V$ be the resulting open set.
Since $V$ meets $Z$, it meets $Y\cap U$. As $Y$ is closed, $Z\subseteq Y$, so

$$
Y\cap(U\cap V)=Z\cap(U\cap V).
$$

The left side is irreducible because it still has closure $Z$. The right side
satisfies $P$ by the shrinking clause applied to $U\cap V\subseteq V$. This
produces a nonempty, relatively open stratum of $Y$.

## Controlling the closures

For a closed set $C$, `withClosedSet` strengthens the property on a piece $s$ to

$$
P(s)\quad\text{and}\quad (s\cap C\ne\varnothing\ \Longrightarrow\ s\subseteq C).
$$

This still holds on generic pieces. On an irreducible closed set contained in
$C$ the extra condition is automatic. Otherwise intersect the original open
set with $X\setminus C$. Irreducibility ensures that the new open set still
meets the irreducible closed set, and every further shrinking avoids $C$.

`partitionClosed` uses well-founded induction on closed sets, with the property
allowed to vary. The empty set has the empty partition. For a nonempty closed
set remove one stratum $A$ as above. It is locally closed, and the remainder is
proper and closed. Apply induction there with $C=\overline A$ in the strengthened
property, then insert $A$ into the resulting finite family.

For any two pieces $s,t$ the induction proves that if $s$ meets $\overline t$,
then $s\subseteq\overline t$, and if also $t$ meets $\overline s$, then $s=t$.
Indeed, a piece in the remainder that meets $\overline A$ lies in it by the
extra condition. Conversely, the closure of a piece in the remainder stays in
the remainder and misses $A$.

`FrontierStratification.exists_stratification` applies this to the whole space.
Two pieces sharing a point meet each other's closures, as do two nonempty
pieces with equal closures. Thus each point has a unique piece, and closure
is injective on pieces. The finite family itself supplies the index type in
the universe of $X$. `PartialOrder.lift` orders the pieces by inclusion of
closures. If $x$ lies in $\overline t$, its piece lies in $\overline t$ by the
induction property, and hence its closure does too. The converse follows from
membership of $x$ in its own piece. This gives the exact frontier equality.

## Unions and labels

* `isClosed_preimage_iff` uses the frontier equality in both directions.
  A closed union containing a fibre contains its closure, so every smaller
  label belongs to the indexing set because each fibre is nonempty. Conversely,
  the union indexed by a lower set equals the finite union of the closures of
  the same fibres.
* `monotone_loci` applies this criterion to the labels with $f(j)\le i$ and to
  those with $f(j)<i$. Both sets of labels are lower. Removing the second
  closed locus from the first gives the locally closed equality locus. This
  works for an arbitrary partial order in an independent universe.
* `exists_generic` chooses a maximal label in the finite nonempty index set
  of an irreducible space. Its complement in the index set is lower, so its
  fibre is open. This nonempty open fibre is dense. The frontier equality now
  puts every point's label below the chosen label, which is therefore greatest.

## Relation to the source

The topological argument abstracts Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), p. 94 around (5.3.3), p. 97,
§§5.4.6–7 and p. 101, §5.6.5 (`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`). The
construction incorporates the frontier refinement into the induction. The
geometric supply of generic pieces and the monotonicity of particular
invariants remain inputs. An antitone invariant such as the dimension in
§5.6.5 uses the order dual for closed superlevel sets.
