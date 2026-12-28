# Comparing the twist on two marked tori

Let \(T,U\) be two `EndoscopicTorus` choices for a common quasi-split
chart with twist \(\theta\). A `TwistComparison` is an isomorphism over
the algebraic closure, induced by conjugation in the ambient group,
which intertwines the restrictions of \(\theta\).
`nonempty_twistComparison` proves that such an isomorphism exists.
The result makes no assertion of rational conjugacy.

Admissibility supplies a preserved Borel pair for each choice. Choose a
conjugator \(x\) by `borelPairConjugacy`. The element \(\theta(x)\)
transports the same pair to the same destination. Hence
\(x^{-1}\theta(x)\) normalizes the first torus and preserves its Borel.
By `weylBorelSimplyTransitive` it centralizes the torus. Thus the
conjugations by \(x\) and \(\theta(x)\) agree there, giving the required
intertwining identity.

## Integral norm kernels

`TwistComparison.lattice` is postcomposition on geometric cocharacters.
For number fields and twists of finite order on the two lattices,
`norm_eq_zero_iff` identifies the kernels of the norm maps on integral
cocharacters. Here is the argument in one direction. By
`cocharacterMap_norm_eq_zero`, a cocharacter in the first kernel has
the form \(i_*a\), where \(i\) includes the image torus. Choose a positive
period \(n\) for the first twist. By `multiple_mem_v` and `image_v`,
\(n i_*a=(1-\theta_*)b\) for some integral \(b\). The comparison carries
this difference to a difference for the second twist, killed by its norm.
The target lattice of that norm is free over \(\mathbb Z\), so multiplication
by \(n\) cancels. The inverse comparison gives the converse.

Finally `mem_dualNorm_iff` transports the image of the dual norm by
pullback. This follows from the annihilator description in
`EndoscopicTorus.mem_dualNorm_range` in the module `PairTateNorm`.
These constructions are derived from the
geometric conjugacy and lattice results above.
