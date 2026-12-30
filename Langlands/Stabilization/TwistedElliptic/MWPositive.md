# Positive representatives and conjugacy

This is the cocycle argument for (3) and (4) on p. 750 of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.1.1. It uses the geometric facts in `MW.Frame.Geometry` and the transport rules of `MWChambers`.

Fix a lift $q$ of the coinvariant $\mu$. Write $W_q$ for its local Weyl group. By `positive_iff`, positivity amounts to alignment from $\sigma q$ to $q$ for every $\sigma$. The central factor $z_\sigma$ does not change the centralizer. In the reverse direction transport between lifts lets us use any representative of $\mu$, and `Raw.transport` supplies a lift satisfying the exact twisted equation. Changing the normalizer lift preserves the Borel test.

For a raw cocycle $\omega$, choose the unique aligned $c_\sigma\in W_q\omega_\sigma$. This choice is locally constant since the point $\sigma q$ and the value $\omega_\sigma$ are locally constant. Write ${}^{\sigma}w=\sigma w\sigma^{-1}$ on the quotient torus. The product $c_\sigma{}^{\sigma}c_\tau$ is aligned by composition. Its difference on the left from $\omega_{\sigma\tau}$ equals

$$
(c_\sigma{}^{\sigma}(c_\tau\omega_\tau^{-1})c_\sigma^{-1})
(c_\sigma\omega_\sigma^{-1})\in W_q.
$$

Uniqueness gives the cocycle identity. The correction fixes $\mu$ and every Weyl element fixes the central translation. Thus the corrected pair is raw and positive. Independence of the local group from the lift and pointwise uniqueness give `unique_positive`.

For (4), suppose $w$ carries the first pair to a raw pair in the same local cosets as the second positive pair. Adjust $w$ on the left at the target to an aligned $v$. The two composites formed by $v$ and the two Galois arrows are aligned. In `intertwines` the difference of the composites factors as the Galois transport of the correction conjugated by the second arrow, the given difference of cocycles, and the inverse correction. Each belongs to the target local group. Uniqueness therefore gives exact intertwining. Changing both lifts gives the based conjugacy test at every pair of lifts. Forgetting the Borel condition yields conjugacy, which in turn implies conjugacy modulo local corrections by taking the correction to be the identity.
