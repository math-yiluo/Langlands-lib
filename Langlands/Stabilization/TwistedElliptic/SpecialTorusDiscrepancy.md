# The conjugator on the ambient torus

For a translation of special factorizations, let $f$ denote the adjusted
comparison point and $d=f\sigma(f)^{-1}$. On the original torus the
alignment is conjugation by $f$, so $d$ conjugates the Galois translate
of the aligned point to the alignment of its Galois translate.

In the enlarged group the defining equation for the translation reads
$c d=b k t$, with $c$ the conjugate of the source centralizing cochain,
$b$ the target cochain, $k$ the image of the translating stable cover
factor, and $t$ in the stable torus. Both centralizing cochains lie in
the respective original maximal tori by `enlargementCentre`. Thus $c$
and $b$ commute with the desired output, and $t$ commutes with the
input. The group calculation `remove_torus` shows that $k$ gives the
same conjugation on the input as $d$ does.

The comparison on stable covers identifies the two diagonal subgroups,
so the translating factor has a geometric preimage. The commuting
squares of the test maps identify its projected conjugate with $k$.
Injectivity of the diagonal followed by the closed immersion into the
enlargement gives `torus_discrepancy` on geometric points.
