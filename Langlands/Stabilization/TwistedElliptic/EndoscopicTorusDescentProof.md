# Toral descent via a regular cocharacter

`endoscopicTorusDescent` proves `EndoscopicTorusDescentStatement`.
The special cochain acts on the stable centralizer by inner
automorphisms. The pointwise descent calculation only needs to put the
remaining factor in the chosen torus. The proof obtains this directly
from a regular cocharacter.

## A cocharacter in the stable centralizer

Work over the algebraic closure and write $\alpha=\theta^*$ and
$\beta=\operatorname{Int}(q)\alpha$. By admissibility there is an
$\alpha$-stable Borel pair $(B,T)$ with the prescribed torus.
Since $q\in T$, conjugation by $q$ preserves both subgroups.
`exists_preserved_pair` proves this for the images of the two
inclusions, translating membership in the geometric point range by
`mem_closure_iff`.

The chart supplies a pinning preserved by $\alpha$. Let $\lambda$ be
its sum of positive coroots. In `invariant_cocharacter`,
`positiveCorootGm_comp` gives $\alpha\lambda=\lambda$.
Genericity, `genericCentralizer` and `maximalTorusCentralizer` show
that the dynamic centralizer of $\lambda$ is the pinned torus $T_0$.
By `regularCocharacterBorel` its dynamic parabolic $B_0$ is a Borel.
Both subgroups are preserved by $\alpha$ by functoriality.

By `borelPairConjugacy` there is $g$ taking $(B_0,T_0)$ to $(B,T)$.
The element $y=q\alpha(g)$ does the same, since $\beta$ preserves
$(B,T)$. The lemma `same_range` makes this comparison for each
subgroup. Thus $g^{-1}y$ normalizes $T_0$ and preserves $B_0$.
Simple transitivity of the Weyl action on the Borels containing
$T_0$ implies that $g^{-1}y$ centralizes $T_0$. Since $\lambda$
factors through $T_0$, it follows that
$$
\beta\operatorname{Int}(g)\lambda
  =\operatorname{Int}(y)\lambda
  =\operatorname{Int}(g)\lambda.
$$
Hence $\chi=\operatorname{Int}(g)\lambda$ is fixed by $\beta$ and
its dynamic centralizer is $T$.

`cocharacter_mem_I` factors $\chi$ through the full fixed group of
$\beta$. Its source $\mathbb G_m$ is connected, so it factors through
the identity component, which `neutral_le_stable` places in the stable
centralizer $I_q$. Now if $b$ commutes with $I_q(\bar F)$, it commutes
with every $\chi(a)$ for $a\in\bar F^\times$. Since $\mathbb G_m$ is
smooth and hence reduced, `hom_ext_rationalPoints` gives
$\operatorname{Int}(b)\chi=\chi$ as morphisms. The identification of
the torus centralizer with the dynamic centralizer then gives
$b\in T(\bar F)$. This is `mem_range_of_centralizes_I`.

## The descent equation

Let $(q,a)$ be the special pair. Fix $\sigma$ and take
$c\in I_q(\bar F)$ inducing the same conjugation as $a_\sigma$
on $I_q(\bar F)$, as in `LPair.Special`. Then
$b=c^{-1}a_\sigma$ centralizes $I_q(\bar F)$ and therefore belongs
to $T(\bar F)$. By `stable_le_full`, the element $c^{-1}$ fixes $q$
under twisted conjugation (`fixed_of_mem_I`). With the right action
convention of `TwistedSpace.conj_mul` this gives
$$
b^{-1}q\alpha(b)=a_\sigma^{-1}q\alpha(a_\sigma).
$$
`toralDescent_of_special` lifts $b$ to a geometric point of the
torus model and substitutes this equality in the descent equation
of the original pair. This proves the consequence of Labesse III.4.4
needed for the conorm, without requiring a comparison between two
different special cochains.
