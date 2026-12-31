# Geometric lifts in a central extension

The lemmas in `CentralSequence.Boundary` derive the connecting map used in
`CentralRationalIndicesProof` directly from the definition of `CentralSequence`.
The quotient is surjective on geometric points by the lifting theorem for a
surjective morphism locally of finite type over an algebraically closed field.
For $r\in H(F)$ choose a lift $x\in B(\bar F)$. There is a unique $z_\sigma$
with

$$ k(z_\sigma)=x\sigma(x)^{-1}. $$

Exactness on points gives existence. Injectivity of $k$ lets one check the
cocycle identity and local constancy in $B(\bar F)$. Conversely, `neutral_iff`
identifies this formula with neutrality of the pushed class. The image of such
an $x$ is Galois fixed, so affine descent produces $r$.

If $x,y$ define cohomologous cocycles via $a\in K(\bar F)$, then
$x^{-1}k(a)y$ is fixed and descends to $b\in B(F)$. Conversely, if $b$ maps
to $\pi(x)^{-1}\pi(y)$, the kernel element $xby^{-1}$ supplies the cohomology
relation. This proves `eq_iff`.

For `local_iff`, write $d$ for the diagonal map from geometric points and
$e$ for extension from adelic points to geometric adelic points. An adelic
lift $b$ of $r$ gives a kernel element $t$ with $k(t)=d(x)e(b)^{-1}$.
Its coboundary is $d(z_\sigma)$. Conversely, given such a trivialization $t$,
the element $k(t)^{-1}d(x)$ is fixed. `exists_extend_of_fixed` descends it to
an adelic lift, using injectivity of scalar extension on the quotient to verify
its image. Thus the criterion uses exactly the geometric adeles of `ShaOne`.
