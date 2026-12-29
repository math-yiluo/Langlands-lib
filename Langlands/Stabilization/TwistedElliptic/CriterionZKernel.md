# Reflection of local triviality through a z-extension

Let \(p:H\to G\) be a z-extension over a number field \(F\).
`Adelic.zExtension_locallyTrivial` concerns an \(H\)-cocycle on an affine
faithfully flat cover of \(\operatorname{Spec} F\). If its projection to
\(G\) is trivial over every completion, then so is the original cocycle.
This is the kernel calculation needed to use a simply connected derived
group in the study of the obstruction of Labesse, *Stable twisted trace
formula, elliptic terms*, §IV.2.

## Lifting the cochain

`isTrivial_of_quotient` treats an affine faithfully flat homomorphism over
an arbitrary base. Suppose the image of the cocycle on a cover \(U\)
is the coboundary of \(y:U\to G\). Pass to the cover
\(V=H\times_{G,y}U\). The first projection lifts \(y\) over \(V\).
The twist by this lift takes values in the scheme kernel. Consequently,
vanishing of kernel cocycles on affine faithfully flat covers suffices
by `Cocycle.isTrivial_of_kernelTwist`. Triviality descends from \(V\)
to \(U\) by `Cocycle.IsTrivial.of_refine_fpqcCover`.

## The induced kernel

For a field extension \(K/F\), `zKernelIso` identifies \(\ker(p_K)\)
with the scalar extension of the induced torus in the z-extension.
It uses `kernelBaseChangeIso` and the isomorphism between the given
representative of the quotient subgroup and the scheme kernel.
By `inducedTorusWeilDecomposition`, that torus is the restriction of
scalars of \(\mathbf G_m\) for a product \(B\) of finite field extensions.
After base change the algebra is \(K\otimes_F B\). The semilocal
vanishing theorem `Cocycle.isTrivial_of_weilPresentation_of_semilocal`
therefore applies. `zExtension_isTrivial` combines this with the lifting
argument, and the final lemma applies it to the pullback cover at each
infinite and finite place.
