# Twisted standard parabolics, signs and cutoffs on pinned GL₃: proof

`Langlands.TraceFormula.TwistedParabolic.pinnedThree` proves
[`PinnedThreeStatement`](PinnedThreeStatement.md) over every field $F$. Fix an automorphism
$e$ of split $\mathrm{GL}_3$ satisfying `Endoscopy.Truncation.IsPinned`. Write $i$ for the
diagonal torus, $\nu$ for `upperCocharacter F 3`, $a=e_0-e_1$ and $b=e_1-e_2$ for
`simpleRootCharacter F 0` and `simpleRootCharacter F 1`, $\Delta$ for
`simpleRelativeRoots i ν`, and $P_J$, $M_J$ for `standardParabolic i ν J` and
`standardLevi i ν J`. The proof first computes how $e$ acts on standard parabolics and Levis.
Everything else then follows from the general results [`based`](BasedProof.md),
`standardParabolicEndpoints` and `standardParabolicOrder`, together with finite
combinatorics on the two-element set $\Delta$.

## Standard subgroups under a pinned involution of GL_n

The public lemma `comap_standard_reverseCharacter` holds for every $n$. Let $J$ be a set of
simple roots of the upper chamber and let $\vartheta$ be `reverseCharacter F n`, the negated
reversal $\chi\mapsto -\chi\circ w_0$ of characters of the diagonal torus. Then

$$
e^{-1}(P_{\vartheta(J)})=P_J,\qquad e^{-1}(M_{\vartheta(J)})=M_J
$$

as subgroup functors. Here $e^{-1}(H)$ denotes `H.comap e.hom`. For the proof,
`exists_cuts_blockSimpleRoots` writes $J$ as the set `blockSimpleRoots F (shape s)` of
uncut adjacent characters for some set of cuts $s$, and
`reverseCharacter_blockSimpleRoots` identifies $\vartheta(J)$ with the set for the reflected
cuts `reflect s`. By `standardParabolic_blockSimpleRoots` and
`standardLevi_blockSimpleRoots`, both standard subgroups are block subgroups
`blockShapeParabolic` and `blockShapeLevi`. The two equalities are then the fields
`parabolic` and `levi` of `IsPinned.reversesBlocks`.

## The rank-three computations

* $\Delta=\{a,b\}$ follows from `GeneralLinearStandardFamily.simpleRelativeRoots_eq`, which
  gives $\Delta$ as the range of `simpleRootCharacter F` on `Fin 2`. Also $a\ne b$, by
  `simpleRootCharacter_injective`.
* `reverseCharacter_simpleRootCharacter` gives $\vartheta(a)=b$ and $\vartheta(b)=a$, since
  `Fin.rev` exchanges $0$ and $1$ in `Fin 2`. Hence $\vartheta(\varnothing)=\varnothing$,
  $\vartheta(\{a\})=\{b\}$ and $\vartheta(\{b\})=\{a\}$. In general
  $\vartheta(\Delta)=\Delta$, which is `reverseCharacter_simpleRelativeRoots`.
* The lemma above at $J=\varnothing$ gives `FixesPair i ν e`. At $J=\{a\}$ and $J=\{b\}$ it
  gives the exchange $e^{-1}(P_{\{b\}})=P_{\{a\}}$ and $e^{-1}(P_{\{a\}})=P_{\{b\}}$.
* $P_\Delta=\top$ is the third clause of `standardParabolicEndpoints`. The general linear
  group is connected reductive by `isConnectedReductive_generalLinear`, the diagonal torus is
  maximal split by `isMaximalSplitTorus_diagonalTorus`, and $\nu$ is generic by
  `upperCocharacter_generic`.
* The injectivity clause of `standardParabolicOrder` shows $P_{\{a\}}\ne P_{\{b\}}$, since
  $\{a\}\ne\{b\}$.

## Stable standard parabolics

Let $J\subseteq\Delta=\{a,b\}$. By `Set.subset_pair_iff_eq`, $J$ is one of $\varnothing$,
$\{a\}$, $\{b\}$ and $\{a,b\}$. The parabolic $P_\varnothing$ is stable by `FixesPair`.
For $P_\Delta$, stability follows from the lemma above at $J=\Delta$, because
$\vartheta(\Delta)=\Delta$. Suppose $P_{\{a\}}$ were stable. Then the exchange would give
$P_{\{a\}}=e^{-1}(P_{\{a\}})=P_{\{b\}}$, which is impossible. The case $\{b\}$ is the same.

## Based actions

Since `FixesPair i ν e` holds, `based` provides a `BasedAction i ν e`. It also shows that
every based action $\beta$ satisfies `BasedAction.Transports`. Write $c$ for
`characterLattice.congr β.torus`. Then $c(a)$ is a simple root by `β.simple`, so $c(a)$ is
$a$ or $b$. Transport at $\{a\}$ gives $P_{\{a\}}=e^{-1}(P_{\{c(a)\}})$. If $c(a)=a$, the
exchange would turn this into $P_{\{a\}}=P_{\{b\}}$. Therefore $c(a)=b$. Since $c$ is
injective, $c(b)\ne c(a)=b$, and so $c(b)=a$. Evaluating the permutation `β.perm` at $a$,
by `BasedAction.perm_val`, shows that `β.perm ≠ 1`.

## Orbits, indices, exponents and signs

`Orbit σ` is the quotient of $\Delta$ by `Equiv.Perm.SameCycle σ`.

* For $\sigma=1$, `Equiv.Perm.sameCycle_one` makes the quotient map bijective. Hence
  `Nat.card (Orbit 1) = Nat.card Δ = Set.ncard {a, b} = 2`. The exponent at $\varnothing$
  counts the orbits in $\varnothing^c$, which are all of them, so it is $2$.
* For $\sigma$ = `β.perm`, we have $\sigma(b)=a$, so $b$ and $a$ are in the same cycle by
  `Equiv.Perm.sameCycle_apply_right`. Every orbit is therefore the orbit of $a$, and
  `Nat.card (Orbit σ) = 1`, by `Nat.card_eq_one_iff_exists`. The type of orbits is then a
  subsingleton, so every index is $\varnothing$ or `Set.univ`. The exponents are
  `Nat.card` of $\varnothing^c=$ `Set.univ` and of `Set.univ`$^c=\varnothing$, namely $1$
  and $0$, which gives the signs $(-1)^1=-1$ and $(-1)^0=1$. From the definition of
  `roots`, `roots σ ∅ = ∅` and `roots σ Set.univ = Δ`.

## The twisted cutoffs

Let $\omega_x$ denote `ArthurRelative.weight hG hi ν D Δ x`. Every orbit $o$ satisfies
`roots σ {o} = Δ`, since all simple roots lie in $o$. So `members hG hi σ o` is the finset
$\{a,b\}$, and `orbitWeight` evaluates to
$\tfrac12\bigl(\omega_a(v)+\omega_b(v)\bigr)$, by `Finset.card_pair` and
`Finset.sum_pair`. Unfolding `tauHat` and `strict` with `LinearMap.pi_apply` for
`project` gives the two cutoffs:

* `tauHat hG hi D σ ∅ v` is $1$ exactly when $\tfrac12(\omega_a(v)+\omega_b(v))>0$ holds for
  the single orbit, that is, exactly when $\omega_a(v)+\omega_b(v)>0$;
* `tauHat hG hi D σ Set.univ v` is $1$, because the condition ranges over the empty set
  `Set.univ`$^c$ of orbits.

## Sources

The statement is a direct computation from the definitions of [Based](Based.md) and
[Cutoff](Cutoff.md) on GL₃, as described on the page of
[`PinnedThreeStatement`](PinnedThreeStatement.md). That page cites the rational class sum of
Labesse–Waldspurger for the twisted standard parabolics, the orbit index and the cutoff, and
AGIKMS §1.4 for the pinned involution. The proof above is not quoted from a source.
