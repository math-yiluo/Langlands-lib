# Independence of the ambient adelic class group

`TorusResolution.ambientClass_equiv_of_inner` gives a group isomorphism
between the ambient class groups computed by any two torus resolutions whose
ambient groups are identified over the algebraic closure up to inner twisting.
It does not require a relation between the source groups of the resolutions.
`TorusResolution.ambientClass_card_of_iso` gives equality of the orders for
isomorphic ambient groups over the base field.

The proof evaluates the comparison of `AmbientTorusComparison` in the
three-term cochain formalism of `CochainTransport`. Write $C(T)$ for the
adelic classes of $T$ and $C(f)$ for `FixedTate.onClasses` of a geometric
morphism. By `twist_eq_conjugate` the two descriptions of conjugation
agree on tori, since they agree after precomposition with every geometric
cocharacter. Thus `FixedTate.onClasses_action` gives
$C({}^\sigma f)(\sigma x)=\sigma C(f)(x)$. This applies to each of
$a,b,d_\tau$ in the geometric comparison.

The shifted row has coefficients $C(T_{\mathrm{sc}}),C(T),1$. Use
$C(a),C(b)$ on the first two groups and the identity on the third. The
correction for the Galois action is

$$
 U_\sigma(y)=C(d_\sigma)(\sigma y).
$$

The two equations for the Galois differences of $a,b$ give precisely the
first two action equations of `CoeffComplex.Transport`, by functoriality and
additivity of evaluation. The equation for $d_{\sigma\tau}$ gives
$\sigma U_\tau(y)=U_{\sigma\tau}(y)/U_\sigma(\tau y)$. The other corrections
are trivial. For each $y$, both $d_\sigma$ and $\sigma y$ are locally constant
in $\sigma$, as required for the transport to act on continuous cochains.

The geometric isomorphisms induce bijections on classes by
`TorusResolution.classes_bijective`. Thus `Transport.onH0_bijective` gives a
bijection on degree zero of the shifted rows, which computes the ambient
abelianized degree-one class group. A base-field isomorphism has invariant
base change, so the identity conjugator suffices in the assertion about
orders. The comparison itself does not require a finiteness hypothesis.
