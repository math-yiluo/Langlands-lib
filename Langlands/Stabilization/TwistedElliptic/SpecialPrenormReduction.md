# Assembling the special prenorm theorem from its steps

The theorem `specialPrenormReduction` proves
`SpecialPrenormReductionStatement` from `SpecialPrenormSteps`. Given the
centre facts of Lemma III.4.4 (`SpecialCentreStatement`), Proposition III.3.4
(`PrenormExistenceStatement`), Proposition III.4.8
(`QuasiSplitSpecialPairStatement`) and the inner-form assertion for special
prenorms (`SpecialInnerStatement`), it derives `SpecialPrenormStatement`,
that is, Labesse, *Stable twisted trace formula: elliptic terms* (2004),
Theorem III.4.9 on p. 509 together with the uniqueness part of
Lemma III.4.4 on p. 504. The argument follows Labesse's proof of III.4.9.
The only external result it uses is `LPair.stable_iff_equivalent` from
`PrenormProof` (Lemma III.3.6), with the equivalence relation
`LPair.equivalent_equivalence`.

## Auxiliary lemmas

- `LPair.IsPrenorm.of_conjugate`: if \(A\) is a prenorm of \(p\) with
  transporter \(x\) and \(B\) is conjugate to \(A\) by \(y\), then \(B\) is a
  prenorm of \(p\) with transporter \(y^{-1}x\). The point equation follows
  from `TwistedSpace.conj_mul`. The cochain equation
  \(b_\sigma = y^{-1}a_\sigma\,\sigma(y)\) becomes the translated cochain
  of \(y^{-1}x\) after rewriting \(\sigma\) on products and inverses.
- `LPair.special_decomposition` (Lemma II.2.3 as used in III.4.4): for a
  special pair \((q,a)\) and \(\sigma\), choose \(c\in I_q\) inducing the
  same conjugation on \(I_q\) as \(a_\sigma\). Then \(c^{-1}a_\sigma\) lies in
  \(J_q\), since \(I_q\subset J_q\), and commutes with every element of
  \(I_q\). By the third centre fact it is central in \(J_q\), so
  \(a_\sigma = c\,b\) with \(c\in I_q\) and \(b\in Z(J_q)\).
- `LPair.cochain_ratio_mem_I_of_special` proves the pointwise claim of
  III.4.4 for two special pairs \((q,a)\) and \((q,a')\) over the same point.
  Write \(a_\sigma = c\,b\) and \(a'_\sigma = c'\,b'\). Both
  pairs satisfy the descent equation of an \(L\)-pair at \(\sigma\), so
  \(a_\sigma\) and \(a'_\sigma\) conjugate \(q\theta^*\) to the same point.
  Since \(c\) and \(c'\) fix \(q\theta^*\), the element \(b\,b'^{-1}\) fixes
  \(q\theta^*\). It lies in \(Z(J_q)\), so it lies in \(I_q\) by the fourth
  centre fact. Hence
  \(a'_\sigma a_\sigma^{-1} = c'\,(b\,b'^{-1})^{-1}c^{-1}\in I_q\).
- `LPair.equivalent_of_special` takes the transporter \(y=1\). It fixes
  the common point, and the cochain condition of `LPair.Equivalent`
  simplifies to the pointwise claim above.

## The main proof

Existence: for a rational quasi-semisimple \(p\), III.3.4 gives a prenorm
\(A\). III.4.8 gives a special pair \(B\) conjugate to \(A\) with
quasi-split stable centralizer, and \(B\) is again a prenorm of \(p\) by
`LPair.IsPrenorm.of_conjugate`. Its point is the required special prenorm.
The descent and inner-form clauses of `SpecialPrenormConclusion` are
`SpecialInnerStatement` applied to each special prenorm pair.

Stable comparison for rational quasi-semisimple \(p\) and \(s\):

- If \(p\) and \(s\) are stably conjugate, take special prenorm pairs \(A\)
  of \(p\) and \(B\) of \(s\) from the existence step. They are equivalent by
  `LPair.stable_iff_equivalent`, so their points are stably conjugate
  special prenorms.
- Conversely, suppose \(q\) and \(r\) are special prenorms of \(p\) and \(s\),
  realized by special prenorm pairs \(A_1\) and \(B_1\), and that equivalent
  special pairs \(A_2\) over \(q\) and \(B_2\) over \(r\) exist. Uniqueness
  gives \(A_1\sim A_2\) and \(B_2\sim B_1\). By transitivity \(A_1\sim B_1\),
  and `LPair.stable_iff_equivalent` shows that \(p\) and \(s\) are stably
  conjugate.

The first conjunct of `SpecialPrenormStatement` is
`LPair.equivalent_of_special`.
