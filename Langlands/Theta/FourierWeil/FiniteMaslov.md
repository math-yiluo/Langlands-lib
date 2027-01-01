# Maslov scalar of finite Fourier intertwiners

Fintzen–Kaletha, arXiv:2611.31396v1, Theorem A.8.3, p. 92, for a finite field of odd characteristic and counting measures, reads

$$F_{L,M}F_{M,N}F_{N,L}f=\widetilde\gamma_\psi(\tau(L,M,N))\,f.$$

Here the character is nontrivial, $V$ is finite and $L,M,N$ are each equal to their orthogonal for the alternating form $\eta$. In particular this includes the finite symplectic case. `maslovPhase` is the right-hand scalar as a point of the unit circle. It applies `WittGauss.gammaTilde` to `Witt.maslov`, with the cyclic quadratic form of Definition A.2.2, p. 75, and the half argument of Definition A.7.4, p. 90. The identity `fourier_maslov` uses the actual induced function spaces and the order of composition displayed above.

By `fourier_triple` the operator multiplies by $z=w_{L,M}w_{M,N}w_{N,L}S$, where $S$ is `tripleSum`, the unnormalized sum of $\psi(q/2)$ over the full product. Each factor operator preserves the quotient scalar product by `fourier_unitary`. To see that $|z|=1$, take the indicator `originVector` of $L$. It satisfies the equivariance condition because $\eta$ vanishes on $L\times L$, and equals one at zero. Thus its positive squared norm can be cancelled in the equality of the pairings before and after scalar multiplication.

The product of weights is positive, so $z=z/|z|=S/|S|$. By `WittGauss.gamma_classOf` the latter is the Weil character for the half argument of the additive character evaluated on the radical quotient. This proves `weighted_tripleSum` without a transversality or nonsingularity assumption on $q$. Applying the triple identity to $F_{L,N}f$ and cancelling inverse factors yields the useful two-operator rule `fourier_comp`.
