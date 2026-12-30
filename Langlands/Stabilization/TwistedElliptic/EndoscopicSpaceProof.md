# Realization of the endoscopic group

`endoscopicSpace` proves `EndoscopicSpaceStatement`, the existence and
comparison of the quasi-split group in Labesse, *Stable twisted trace formula:
elliptic terms* (2004), §IV.3, pp. 516–518. The input includes the root
system conditions on `T.endoPairs κ`. The comparison specifies the effect of
the isomorphism on conorms of central points and leaves its action on the rest
of the torus unspecified.

The proof applies `endoscopicSpaceReduction` to three results at the same
universe level.

1. `torusRealization` applies to the torus `T.coinv` over the number
   field. The reducedness and Galois stability in `T.SystemProperties κ`
   give the hypotheses for realizing `T.endoPairs κ` in a quasi-split group
   with maximal torus embedding `i`.
2. `centralRootKernel` detects central geometric points by evaluating all
   roots of a maximal torus. Suppose `T.incl x` is central. The inverse twist
   preserves this condition, so every factor in the product of root values
   along a twist orbit is one. This product evaluates the orbit sum, the
   pullback of the norm root along `T.norm`. Raising it to the prescribed
   power still gives one. Thus every selected endoscopic root takes value one
   at `T.conorm x`. Applying the criterion to `i` proves the centrality
   required for `T.Realization κ`.
3. For any two realizations the two sets of geometric pairs on `T.coinv`
   agree, since both equal `T.endoPairs κ`. `commonTorusComparison`
   gives an isomorphism over the number field agreeing with the two embeddings
   on points whose first image is central. Each `T.conorm x` in the comparison
   condition has this property by the first realization's `central` field.
   This proves `T.Comparable κ` for the two realizations.
