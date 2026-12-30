# Character coordinates for the torus resolution

This module puts the resolution in the form used by `ApproximationCycles`.
The construction uses character evaluation as in
`Langlands.GroupScheme.Torus.RealTorusPoints`, with a general splitting
field and test algebra so that it also applies to adelic tensors.

For a torus $U$ over $F$ split by $E$ write $X_U=X^*(U_E)$, written
multiplicatively in the point formula. For any $E$-algebra $B$ with the
compatible $F$-algebra structure, `coord_bijective` identifies

$$
 U(B)\ \simeq\ \operatorname{Hom}(X_U,B^\times).
$$

First take the corresponding point of $U_E$ by affine base change. Characters
separate such points by `SplitCharacterPoint.ext_of_isSplitTorus`. Conversely,
transport a given homomorphism to units of the global sections of
$\operatorname{Spec}B$ and use `characterLattice.pointCharactersEquiv` to
produce the point. The global sections isomorphism recovers the original
values. The construction commutes with changes of test algebra and with maps
of tori, the latter acting by precomposition with pullback of characters.

For $s\in\operatorname{Aut}_F(E)$ a semilinear map is treated as an
$E$-linear algebra map from the test algebra twisted by $s^{-1}$.
`coord_semilinear` applies the Galois character evaluation formula to that
twisted point. For $B=E\otimes_F\mathbb A_F$, transport the values to
$\mathbb A_E^\times$ using `numberFieldAdeleTensorEquiv`. Compatibility of
this equivalence with the action follows on pure tensors and then by
additivity. Thus `ideleCoord_action` gives exactly the action
$(sp)(\chi)=s(p(s^{-1}\chi))$. The inclusion of $E$ in the tensor gives
principal ideles by `ideleCoord_diag`.

Finally `diagram` uses the four character groups of the resolution

$$
 S_{\rm sc}\xrightarrow{f}T_{\rm sc}\xrightarrow{v\circ r}V
 \xleftarrow{v}T.
$$

The complex identity on points gives the zero composite by evaluation at the
identity morphism of $S_{\rm sc}$, followed by base change and pullback.
The quotient hypothesis gives surjectivity of $v$, preserved by base change.
The split target is integral, so the pullback on characters is injective by
`TorusSurjectionIsogenySection.pullback_injective_of_surjective`. The split
character lattices are free over $\mathbb Z$, giving `diagram_free`.
