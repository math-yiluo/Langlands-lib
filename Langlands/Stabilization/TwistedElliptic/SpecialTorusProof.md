# The fixed torus and anisotropy at a special point

`specialTorus` proves `SpecialTorusStatement`. For a special datum `X` aligned with an elliptic endoscopic torus `T`, the map from $S_{\rm sc}$ into $T_{\rm sc}$ factors through the fixed torus $U_{\rm sc}$, and $S_{\rm sc}$ is anisotropic. Here $S_{\rm sc}$ is the chosen maximal torus in the simply connected cover of the derived group of the connected stable centralizer. This provides the projection used in Labesse, *Stable twisted trace formula: elliptic terms*, Lemma II.4.4. The proof uses the alignment, the resolution identities and ellipticity of `T`. It needs no further use of ellipticity of `X`.

## Cancellation on maps from tori

For maps from a torus, postcomposition by the projection of a simply connected derived cover to the original group is injective. Indeed, the derived subgroup inclusion is monic, and `finiteHom_cancel` applies to the finite covering map because the source torus is smooth, connected and affine.

For a resolution `R`, write $r:T_{\rm sc}\to T$ and $f:S_{\rm sc}\to T_{\rm sc}$. In `cancel_r_of_torus`, the equation `R.r_spec` identifies the projection followed by the ambient torus inclusion with the restriction of the ambient cover. Cancel that cover, then the inclusion of $T_{\rm sc}$. In `cancel_f_of_torus`, `R.f_spec` and `R.square` identify the composite through the ambient cover with the composite through the centralizer cover. Cancel the inclusions of the centralizer and its identity component, the centralizer cover, and finally the inclusion of $S_{\rm sc}$.

## Factorization and cocharacters

Transport `X.R.f` across the alignment `a` to get $u:S_{\rm sc}\to T_{\rm sc}$. Write $v:T\to V$ for the quotient in `T.R`. The composite $v r u$ vanishes. In fact, after applying the alignment isomorphism on quotients, `a.overQuotient` and `a.square` identify this composite with the consecutive differentials in `X.R.complex`. This is the calculation in `Alignment.exists_fixed_map`.

By `T.difference`, applying `T.image` to the zero composite gives $(ru)\theta(ru)^{-1}=1$ on the universal point of $S_{\rm sc}$. Thus $ru$ is fixed. The identities for the lifted twist show that $u$ and its twist have the same projection under $r$. Cancellation proves that $u$ itself is fixed. In `factor_fixed_of_quotient_zero`, `T.fixedSc` now lifts the universal point through the inclusion `T.j`. The lift is a homomorphism because its composite with the monic inclusion is one. This gives $g:S_{\rm sc}\to U_{\rm sc}$ with `g ≫ T.j = u`.

Finally, in `Alignment.anisotropic_of_fixed_map`, every $F$-cocharacter of $S_{\rm sc}$ becomes zero under $g$ because $U_{\rm sc}$ is anisotropic. Composing with `T.j` and undoing the alignment shows that the cocharacter becomes zero under `X.R.f`. Apply `cancel_f_of_torus` with source $\mathbb G_m$ to see that the cocharacter itself vanishes. The criterion `isAnisotropic_of_cocharacter_eq_zero` finishes the proof.
