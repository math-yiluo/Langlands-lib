# The ambient row and inner forms

Let \(R\) be a torus resolution of \(I\to G\) over a number field \(F\).
Fix a geometric isomorphism \(G_{\bar F}\simeq H_{\bar F}\) satisfying
`Singular.IsInnerGeometric`, and a choice \(a\) of maximal torus and
derived cover for \(H\). Then `TorusResolution.ambientTate` gives a group
isomorphism
\[
 R.\mathrm{AmbientClassH1}\ \simeq\
 \bigl(\pi_1(H,a)_{\Gamma_F}\bigr)_{\mathrm{tors}} .
\]
The left side is degree zero of the shifted ambient complex of torus
classes from `EllipticIndex`. The right side uses the Galois action
`centreAction a`. This is a consequence of the lattice presentation
form of Tate–Nakayama and inner invariance of the algebraic fundamental
group.

The torus and cover in the ambient row give `ambientChoice` for \(G\).
Its canonical preimage torus and \(R.T_{\mathrm{sc}}\) represent the
same subgroup functor of the simply connected cover. The resulting
`ambientPreimageIso` respects the maps to the maximal torus, by
cancellation against its inclusion. Compose the quotient map on
cocharacters with the Galois equivariant linear equivalence from
`Singular.innerFundamental`. Its kernel is still the image of the
preimage torus. Transport this presentation across the square above to
obtain `innerPresentation` for the actual map \(R.r\). Applying
`LatticePresentation.torsionEquiv` proves the comparison.

`TwistedInnerForm.isInnerGeometric` converts the descent convention of a
twisted inner form to the geometric one, using the inverse conjugator.
`isInnerGeometric_refl` handles the identity. For the identity resolution
problem \(I=G\), `centreDuality_of_sha` uses `ConnectedTamagawaStatement`
only to obtain a resolution. It retains as a hypothesis the equivalence
of the localization kernel `ShaOne G` with the complex character group
of `kerOne` for the chosen action.
