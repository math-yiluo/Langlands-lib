# Galois invariance of the pinned positive coroot sum

`pinnedCorootDescent` proves `PinnedCorootDescentStatement`. Write $e$
for transport of cocharacters along the identification of the pinned
torus with the base change of the ground-field torus $T$. For each
Galois element $\sigma$, let $g=e^{-1}\sigma e$ on the pinned lattice.

`GaloisCompatiblePinningData.action_coroot` gives the action of $g$
on simple coroots. Expanding each coroot in simple coroots shows that
$g$ preserves the integral coroot span. Thus for the sum $\nu$ of
the positive coroots, $g\nu-\nu$ belongs to this span.

Every simple root pairs with $\nu$ to give $2$. Transport of the
simple roots by `action_root` and invariance of the character and
cocharacter pairing give the same value on $g\nu$. By
`RootDatum.DominantMultiple.eq_zero_of_mem_corootSpan` the difference
vanishes. Hence $e\nu$ is Galois invariant. The torus $T$ becomes split
over the given extension, so it is affine. The cocharacter part of
`galoisInvariantLattices` now gives the required cocharacter over the
ground field.
