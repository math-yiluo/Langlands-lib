# Reindexing the classes with special prenorms

For a stable rational elliptic representative \(p\) admitting a special
prenorm, choose one such point and extend it to special data using
`connectedEnlargement` and the assumed measure statement.
`elliptic_of_witness` uses `specialInner` for the specified transporter
and `rationalElliptic` to transfer ellipticity to its model.

In `sum_realized_blocks` let \(T\subseteq S\) be the subtype of such
representatives. The map from \(T\) to stable special classes is injective
by `stable_iff_stablyConjugateSpecial` and uniqueness of representatives
in \(S\). If a special block is nonzero, some pair lies above it.
The block formula forces a nonzero special character sum, so V.3.1 gives
a rational preimage. Transport of its special prenorm to the representative
in \(S\) puts that representative in \(T\) and the block in the image.
Thus extending by zero away from the image preserves the sum.

On the image, `block_eq` evaluates the sum over all pairs above a special
class. The averaged character sum agrees with its rational counterpart by
`averaged_eq`, and `index_rational` identifies the denominators. Restricting
the summable rational family to \(T\) now gives the desired sum over
special blocks.

## The contribution outside the image

`trace_eq_add` applies `summable_pairs` with `specialSpaceStatement`,
`connectedEnlargement`, the finiteness hypothesis and the summability in
V.3.1 for the fixed central average. This gives summability of the individual
terms before any grouping. Summing over the fibres of the projection to
special classes and using uniqueness of the sum identifies the pair series
with the rational subseries over \(T\).

Split the summable series of V.2.1 over \(T\) and \(S\setminus T\).
With \(a(A)\) the pair term evaluated on the fixed central average and
\(b(p)\) the rational character block, the formula becomes
\[
  M.\mathrm{ellipticTrace}(\Gamma,\omega,f)
    = M.\mathrm{twistedTau}(N)
      \left(\sum_{A\in P} a(A) + \sum_{p\in S\setminus T} b(p)\right).
\]
This argument does not require the existence of a special prenorm at
any prescribed rational point.

`pairExpansionCriterion` supplies the index and bracket comparisons by
`specialIndex` and `specialBracket`. Given the pair expansion, take any
stable representative system \(S\), choose a rational system \(\Gamma\)
by `ellipticClasses` and use a pair system provided by the expansion.
Comparing the two formulas and cancelling the positive twisted coefficient
gives zero for the complementary sum. Conversely, `exists_system` supplies
the pair systems. For arbitrary \(\Gamma\) and \(P\), choose \(S\) by
`ellipticClasses` and substitute the assumed vanishing in `trace_eq_add`.
The same result supplies summability over \(P\).
