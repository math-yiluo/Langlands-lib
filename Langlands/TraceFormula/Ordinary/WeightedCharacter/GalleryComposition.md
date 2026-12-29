# Composition in the normed gallery models

Fix `GalleryModels` and a split component of the parameter Levi. Take
three vertices $x,y,z$ satisfying `IsDistanceAdditive`. Thus the
intersection of the first and last radicals lies in the middle radical,
with the same condition on the opposite radicals. Fix continuations
$p:x\to y$, $q:y\to z$, $r:x\to z$.

`GalleryCompositionStatement` gives a positive number $k$ such that
on the whole common regular region of the three forward continuations
the transported maps satisfy $J_q J_p=kJ_r$. For any reverse choices
and real normalizations write $b,d,f$ for their weights, $c,e,g$ for
the corresponding real multipliers and $U,V,N$ for their isometries,
in the order $p,q,r$. Then
$$
 f=k^2bd,\qquad kce=\varepsilon g,\qquad VU=\varepsilon N
$$
on the whole real parameter space for a single sign
$\varepsilon\in\{1,-1\}$. The number $k$ is chosen before the reverse
operators or the normalizations. The sign may depend on those choices.

This combines the quotient Haar measure comparison in
`exists_continuedPair_comp_smul` with the connectedness argument of
`RealCompositionStatement`. The constant sign is useful in comparing
ratios at two parameters because it cancels from those ratios.
