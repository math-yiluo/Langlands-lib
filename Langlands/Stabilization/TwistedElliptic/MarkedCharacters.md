# Rational characters on the marked torus

Let \(T\) be the admissible torus in the quasi-split chart \(G^*\).
Write \(i:T\to G^*\) for its inclusion, \(q:T\to T_\theta\to H\)
for the marked quotient map, and
\(\psi:G_{\bar F}\to G^*_{\bar F}\) for the group isomorphism of the
inner twist. The two maps to \(X^*(T_{\bar F})\) in `MarkedCharacters` are

\[
 \begin{aligned}
  \texttt{endoscopic}:\ X^*(H)_F &\longrightarrow X^*(T_{\bar F}),
    & \chi &\longmapsto (\chi q)_{\bar F},\\
  \texttt{ambient}:\ X^*(G)_F^\theta &\longrightarrow X^*(T_{\bar F}),
    & \eta &\longmapsto \eta_{\bar F}\psi^{-1}i_{\bar F}.
 \end{aligned}
\]

The superscript denotes the kernel of pullback by the twist minus the
identity. The construction uses Labesse, §IV.3, pp. 516–519 and §V.4,
pp. 528–529. It isolates the integral character identification used to
compare the split scalar with the restriction index of Kottwitz–Shelstad,
§6.4, pp. 99–101.

## Injectivity and transport

`injective_of_center` proves that rational characters can be detected on
any subgroup whose image contains the scheme centre. Indeed the image
contains a split component. Equality on the subgroup gives equality on
the component by evaluation on every test scheme, and
`characterRestriction` gives equality on the group.

The centralizer theorem `maximalTorusCentralizer` places the centre in
each maximal torus. On the endoscopic side we use the maximal torus
\(T_\theta\) of \(H\), followed by injectivity along the faithfully flat
quotient \(T\to T_\theta\) and under extension of scalars. On the ambient
side admissibility identifies the geometric image of \(i\) with the
maximal torus of a preserved Borel pair. We can therefore recover the
transported character, undo the transport by \(\psi\), and use injectivity
of scalar extension. This proves `endoscopic_injective` and
`ambient_injective`.

If the two images agree, `transport` identifies the character groups via
their common image. `transport_spec` gives the equality of pullbacks.
Equality of the images is a hypothesis here.

## The adelic equality

`character_conorm` works for any pair with equal pullbacks. For
\(z\) in the positive twisted split centre the defining property
`m.conorm` supplies a point \(t\) of \(T\) over
\(\bar F\otimes_F\mathbb A_F\). Its images under \(i\) and \(q\) are
the linear part of the twisted chart at \(z\) and the extension of
\(m.n(z)\), respectively. The origin cancels from the linear part.
Functoriality of base change and the equality of the two pullbacks
identify the evaluations of \(\chi\) and \(\eta\) over this tensor
algebra. The inclusion of the adeles into it is injective. Naturality of
evaluation into units therefore gives equality of the original ideles
\(\chi(m.n(z))=\eta(z)\).

Taking the logarithm of the normalized idele absolute value gives
`log_conorm`. Applying this equality to `transport_spec` constructs
`identification`, an inhabitant of `ConormIdentification m`, for every
measure system with this marking and the assumed image equality.
