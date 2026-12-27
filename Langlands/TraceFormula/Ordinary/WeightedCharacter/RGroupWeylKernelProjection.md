# Smooth projection for eigenvector rows

`WeylKernelProjectionStatement` concerns a smooth family $T(t)$ on a finite dimensional complex space $X$ and finitely many linear rows $F_i(t):X\to Y_i$ satisfying
$$
F_i(t)T(t)=\mu_i(t)F_i(t)
$$
with smooth scalar functions $\mu_i$ on an open neighborhood of zero. Call a parameter regular if the scalars are pairwise distinct. Assume that zero is in the closure of the regular set. At regular parameters in the neighborhood assume that the scalars have modulus one, the rows are individually surjective, and every eigenvector of $T(t)$ in the common kernel has eigenvalue of modulus at most a fixed $\rho<1$.

The assertion gives a smooth family of idempotents $P(t)$ on a smaller open neighborhood of zero. All rows are unchanged on applying $P(t)$, even at coincidences. At regular parameters two vectors with the same row values have the same projection, so the kernel of the projection there is exactly the common kernel. The rows need no regularity in the parameter.

This internal criterion for the projection used in `WeylSelectionStatement` comes from applying `WeylGapProjectionStatement` to the product of the operators $T(t)-\mu_i(t)I$. Each eigenvalue of the product on the regular common kernel has modulus at least $(1-\rho)^{\#\{i\}}$. The criterion treats the decay estimate as an input.
