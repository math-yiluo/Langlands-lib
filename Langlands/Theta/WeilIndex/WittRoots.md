# The finite Weil character with values in the eighth roots

Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.7, p. 88 and Definition A.7.4 on p. 90, give the codomain \(\mu_8\) and the half-argument normalization. For the finite field case `gammaEight` and `gammaTildeEight` use `rootsOfUnity 8 ℂ`, and composing with its canonical map to `Circle` recovers the two characters of `WittGauss`. The half-argument normalization requires invertibility of two. The argument for `gamma_fourth` works for the finite quadratic Witt group in any characteristic.

To prove the fourth-power bound without diagonalization, take \(a,b\) in the prime field with \(a^2+b^2=-1\) by `CharP.sq_add_sq`. On two copies of the vector space use
\[
 (x,y)\longmapsto (ax+by,bx-ay).
\]
Its square is negation, so this is a permutation. Expanding the quadratic form by its polar form cancels the cross terms, and the sum of the two values becomes \(-q(x)-q(y)\). Reindexing the sum by this permutation shows `total_double_conj`, since conjugating the additive character negates its argument.

For a nonsingular generator the normalized phase on its double is consequently equal to its own inverse. Multiplicativity gives fourth power one on that generator. `QW.hom_ext` applied to the fourth power of the character and the trivial character gives the result on all Witt classes for nontrivial \(\psi\). The eighth-power identity follows immediately, so restriction of the codomain gives the desired homomorphisms.
