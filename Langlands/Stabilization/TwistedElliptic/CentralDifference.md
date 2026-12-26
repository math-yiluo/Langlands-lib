# The central difference on connected components

For a matrix endoscopic datum \(D\) write \(s=D.s\) and
\[
 d(z)=s z s^{-1} z^{-1}.
\]
`CentralDifference.onAut` is a continuous homomorphism from the
automorphisms of the datum to `fixedG L`, the ambient dual centre fixed
by the full \(L\)-group. Restricting to `centralLifts D` and passing to
`centralQuotient D` gives `onQuotient`. The induced homomorphism
`projection` on component groups has the type required in
[RestrictionComparison](RestrictionComparison.md), with target
`CentralComponents (fixedG L)`.

On the ambient dual centre, conjugation by \(s\) acts by the twist
because \(s\) belongs to the twisted coset. This gives the difference
map in the dual diagram of Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §6.4, (6.4.2) and the discussion of (6.4.13), pp. 88,
99–100, with the convention \(\widehat\theta-1\). Inverting this map
changes its sign in additive notation and preserves its kernel and
image. Identifying the kernel with a character cokernel requires further
input.

## Construction

For \(z\in D.\mathrm{aut}\) one has \(zsz^{-1}=cs\) with \(c\) central
in the ambient dual group. Thus \(d(z)=c^{-1}\), and the centrality of
these values gives the multiplication law.

For \(x\in D.\mathrm{group}\) use the conjugation equation of the datum
at both \(x\) and \(z^{-1}xz\). The cocycle values agree because the two
elements project to the same Weil element. They are central in the
ambient dual group, so the equations imply that \(d(z)\) commutes with
the matrix coordinate of \(x\). The section of the projection of
\(D.\mathrm{group}\) to the Weil group then extends this commutation to
the full \(L\)-group. This proves `mem_fixed`.

Every element of \(D.\mathrm{dual}\) commutes with \(s\), so the central
difference kills the kernel of `centralMap D`. Matrix multiplication
and inversion are continuous. The quotient topology gives continuity
of `onQuotient`, hence passage to connected components. In particular
`projection_eq_zero_iff` says that a central lift represents a class in
the kernel exactly when its difference belongs to `neutral (fixedG L)`.
