# Intrinsic kernel of the flag heights

Let $C$ be the centralizer of a regular twisted point $s$ inside the
norm-one adelic group and $\Delta$ its rational subgroup. In
`Ordinary.Truncation.Data`, `regularCompactPart` is the intersection of
the kernels of all continuous homomorphisms $C\to(\mathbb R,+)$ that
vanish on $\Delta$. This definition uses no truncation data.

`flagHeightKernel_eq` identifies the [common kernel](FlagAnnihilator.md)
for any permitted data with `regularCompactPart`.
`mem_flagHeightKernel_iff_powers` gives the equivalent condition on
$a\in C$ that there be a compact $S\subset C$ such that for every
$n\in\mathbb N$ some $d\in\Delta$ satisfies $da^n\in S$.
In particular it is compactness **modulo rational points** that enters
this description.

The argument comes from [compactness for one-sided bounds](FlagRegion.md).
Every coordinate of a flag shift is a continuous real additive character
vanishing on $\Delta$. Conversely, if all the coordinates of $a$ are
nonpositive, the same is true for every $a^n$. The compact representatives
at upper bound zero therefore give the required $S$. For any real
character $f$ as above, the numbers $n|f(a)|$ are then bounded by the
maximum of $|f|$ on $S$, forcing $f(a)=0$. This also proves
`flagHeightRegion_zero`, identifying the nonpositive region with the
intrinsic kernel.

`torusToRegular_mem` applies the power criterion to the image of
the norm-one points of a torus mapping into $C$. It transports compact
representatives from [AdelicTorusCompactCover](../../Global/AdelicTorusCompactCover.md)
and uses functoriality on rational points. For any regular centralizer
model, `centralizerTorusHom` composes the inclusion of the identity
component with the model's map to the ambient group. The fixed subgroup
property puts the image of its norm-one points in $C$, and
`centralizerTorus_mem_regularCompactPart` puts them in `regularCompactPart`.
This uses the torus property of the identity component and allows the
full centralizer to be disconnected.
