# Twisted orbital integration along an inverted central factor

Let \(d : Z\times N \to G\) be an isomorphism of topological groups with \(Z\) commutative. Let \(\theta\) and \(\theta_N\) be group endomorphisms of \(G\) and \(N\) with \(\theta(d(z,n)) = d(z^{-1},\theta_N(n))\), so \(\theta\) inverts the central factor. Fix \(\delta\in N\) and write \(\delta_G = d(1,\delta)\).

Twisted conjugation by \(d(z,n)\) sends \(\delta_G\) to \(d(z^{-2}, n^{-1}\delta\theta_N(n))\). This is `twistedConj_centralProduct`. Suppose \(z^{-1}z^{-1}=1\) forces \(z=1\) in \(Z\). Then `twistedCentralizerCentralProductEquiv` shows that \(n\mapsto d(1,n)\) is a group isomorphism from the \(\theta_N\)-twisted centralizer of \(\delta\) in \(N\) onto the \(\theta\)-twisted centralizer of \(\delta_G\) in \(G\).

Throughout the measure statements, \(G\) and \(N\) are locally compact, Hausdorff and second countable, \(Z\) is second countable, and all three carry their Borel σ-algebras. `twistedOrbitalIntegral_centralProduct` makes the following assumptions:

- \(\theta\) and \(\theta_N\) are continuous.
- \(d\) carries the product of a σ-finite measure \(\mu_Z\) and a Haar measure \(\mu_N\) to a Haar measure \(\mu_G\).
- The centralizer isomorphism carries a right-invariant Haar measure on the small centralizer to one on the large centralizer.
- The two quotient measures are compatible with these Haar measures.
- The twisted orbit function of a compactly supported continuous test \(f\) on \(G\) is integrable for the quotient measure on the large centralizer quotient.

Under these assumptions the \(\theta\)-twisted orbital integral of \(f\) at \(\delta_G\) equals the \(\theta_N\)-twisted orbital integral at \(\delta\) of
\[
n\longmapsto \int_Z f(d(a,n))\,d\bigl((z\mapsto z^{-1}z^{-1})_*\mu_Z\bigr)(a).
\]
The proof pushes \(\nu_N\times\mu_Z\) through the product coordinate map `quotientFactorizationProductMap` to the compatible quotient measure on the large centralizer quotient, using `IsCompatible.map_quotientFactorizationProduct`. Fubini then integrates the central coordinate first. Since the central component of the twisted conjugate is \(a^{-1}a^{-1}\), the inner integral is the integral against the pushforward of \(\mu_Z\).

`twistedOrbitalIntegral_centralProduct_log` treats the case where \(Z\) is isomorphic to \(\mathbb R^I\), written multiplicatively, for a finite index set \(I\). There \(\mu_Z\) is a Haar measure invariant under inversion. Then `map_pow_haar` shows that the squaring map pushes \(\mu_Z\) to \(2^{-|I|}\mu_Z\). The full twisted orbital integral is therefore \(2^{-|I|}\) times the \(\theta_N\)-twisted orbital integral of the central average \(n\mapsto\int_Z f(d(a,n))\,d\mu_Z(a)\).

This is the change of variables relating a twisted orbital integral on an adelic group with a split centre inverted by the twist to the orbital integral of its positive-centre average on the norm-one group. It arises in the twisted trace formula of Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.3, formula (4.6), printed p. 122, registered as `clozel-1991-selfdual-galois`. There the group is the restriction of scalars of the units of a division algebra, and the Galois involution inverts the positive split centre. The factor \(2^{-|I|}\) comes from the Jacobian of the inverse-square map. It is separate from the normalization of the stable twisted terms.
