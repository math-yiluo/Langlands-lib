# Invariant derivatives in the split central decomposition

For a real reductive group of inner type let $M={}^0G$ be its norm-one
subgroup and write $g=a(g)\pi(g)$ with $a(g)\in A_G$ and $\pi(g)\in M$.
The character convention is that of Arthur, *A stable trace formula I*,
§1, pp. 13–14 of the retained PDF, specialized to the split component as
in `ArchNormOne`. The differential formulas here follow from this
factorization and the exponential charts of `ZeroGroupTestFunction`.

`Split.restrictSmooth` is ordinary restriction to $M$.
`Split.mixed_restrict` moves an arbitrary pair of words of left and
right invariant derivatives through restriction by applying the Lie
algebra inclusion to every letter. For each single derivative the
exponential curves agree after inclusion, so one can iterate without
changing the word order.

For a continuous circle character $\zeta$ of $A_G$,
`Split.extendSmooth` sends $f$ on $M$ to
$Ef(g)=\zeta(a(g))^{-1} f(\pi(g))$. Let $D$ be a real linear map
intertwining the exponentials under $\pi$. Write $c(X)$ for the
derivative at zero of $t\mapsto\zeta(a(\exp(tX)))^{-1}$, defined by
`Split.rate`. For either left or right invariant differentiation,
`Split.left_extend` and `Split.right_extend` give
\[
   \partial_X Ef=c(X)Ef+E(\partial_{DX}f).
\]
The proof separates the character and the pullback. Both are smooth by
specializing the smooth extension theorem to the constant function and
the trivial character respectively. Multiplicativity gives the character
derivative, and the hypothesis on exponentials gives the derivative of
the pullback. The product rule from `ArchTruncation` combines them.
