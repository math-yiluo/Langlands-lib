# Recovering the source datum by translation

Let $P,Q$ be matrix pairings with data $U,V$ over the same central
parameter $b$. Assume the ambient markings, the same projection, agreement
on the target embedding, and a transport of the marked spaces along $e$.
For a Baire topological Weil group and **any** full lift $M$ of a total
cycle $z$ on the target, `markedClass_eq_iff_translatedDatum` proves that
$[z]$ is the [marked class](MarkedClass.md) if and only if all of the
following choices exist together.

* The translated cocycle is cohomologous to $b$.
* The translated cosets admit a continuous homomorphic section.
* An equivalence from $U$ to the resulting [translated datum](TranslatedDatum.md)
  aligns the markings along $e$.

In particular, the splitting is constructed in the forward implication.
The criterion concerns translation between given marked data. It does not
assert splitting for an arbitrary class in the kernel of ambient restriction.

## Construction of the section

Choose a [realization](MarkedRealization.md) with aligning matrix $x$.
The conjugate $x s_U x^{-1}$ and the translated twist $s'$ differ by a
central matrix. Conjugation therefore carries $U$'s connected dual group
into the connected centralizer $H'$ of $s'$ by continuity and connectedness.
This is `LiftRealization.conj_dual`.

For a Weil element $w$, the realization gives lifts $g,h$ in $U,V$
with $xgx^{-1}=j(u_w)h$. The ratio of $h$ to the target normalizing lift
lies in the marked torus by the ratio calculation of [MarkedWeil](MarkedWeil.md).
This torus commutes with $j(u_w)$, so $xgx^{-1}$ and the translated Weil
representative differ by an element of the marked torus, hence of $H'$ by
[MarkedTranslate](MarkedTranslate.md). Changing $g$ to any other lift
changes its conjugate by an element of $H'$ by the connected centralizer
argument. Conjugating the continuous homomorphic section of $U$ now gives
`sectionOfRealization`. Triviality of [ambient restriction](MarkedFactor.md)
ensures that the parameter is preserved. The criterion by lifts in
[MarkedBoundary](MarkedBoundary.md) proves equivalence for any correcting
section.

## Converse

The uncorrected translated Weil representative belongs to the translated
group by its fiber description. Conjugating it back using the equivalence
produces a source lift that realizes the exact Weil difference with the
normalizing target lift. The comparison of twists is part of equivalence.
`realizationOfEquivalence` assembles this witness, and
`markedClass_eq_iff_realization` identifies the class.
