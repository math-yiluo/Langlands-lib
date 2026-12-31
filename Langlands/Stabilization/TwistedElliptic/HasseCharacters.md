# Transporting character pairings on Hasse kernels

`HasseCharacters hG` packages the pointed bijection occurring in
`Singular.TorusTargetHasseDuality` for a connected reductive group $G$
over a number field. It sends locally trivial classes to complex
characters of the degree-one localization kernel of the dual centre,
with the trivial class going to the trivial character. No multiplication
on the set of locally trivial classes is required.

For $f:I\to G$, `P.Adjoint Q f` means that
$$
  Q(f_*a)(b)=P(a)(f^*b)
$$
for all classes $a$ and dual classes $b$. This is the naturality property
in the two squares of `Singular.TorusTargetHasseDuality`.
`Adjoint.comp` follows by `Elliptic.hasseKernel_map_comp` on classes and
`Geometric.Descent.Parameter.sha_comp` on dual classes. In a composite
$g\circ f$, given the relation for the composite, `Adjoint.cancel_left`
uses the relation for $f$ and surjectivity of $f_*$ to obtain it for $g$.
`Adjoint.cancel_right` uses the relation for $g$ and surjectivity of $g^*$
to obtain it for $f$.

If both induced maps for $f$ are bijections, `pull` transports $Q$ to
$I$ by evaluating it on $f_*a$ and precomposing the resulting character
with $(f^*)^{-1}$. In the other direction, `descend` transports $P$ to
$G$ using $(f_*)^{-1}$ and precomposition with $f^*$. The neutral class
is preserved by `NumberFieldHasseKernel.map_trivial`. The two adjunction
formulas follow from the inverse identities of these bijections.
