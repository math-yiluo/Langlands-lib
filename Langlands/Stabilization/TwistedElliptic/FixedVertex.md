# Fixed-torus restriction of the absolute Weil class

Let $D$ be an elliptic endoscopic pair with induced geometric point
$\kappa$, in the sense of `EndoscopicPair.Induces`. Choose a finite
Galois level splitting $U_{\rm sc}$, $T_{\rm sc}$ and $V$. For any
representative $(a,d)$ of the absolute Weil class of the character of
$D$, `TorusClass.AtLevel.characterClass_restrict` proves
$$
j^*d=\kappa
$$
as complex unit characters on the geometric cocharacter lattice of
$U_{\rm sc}$. Here $j$ is the inclusion into $T_{\rm sc}$. This
identifies the geometric coordinate in the character construction of
`AbsoluteClass` with the normalized Tate graph of `GeometricCharacter`.

## From a fixed cocharacter to a cycle

The composite $U_{\rm sc}\to T_{\rm sc}\to V$ vanishes by `fixed_zero`.
Base change and postcomposition give `push_fixed` on cocharacters. Thus
$j_*x$ gives a cycle `fixedVertex` with no Weil bars. The vanishing of
the norm of the vertex follows from `vertex_zero` by ellipticity.
Naturality of finite descent and of the lattice norm moves this
calculation through $j_*$. Injectivity on geometric cocharacters
(`j_comp_injective`) then proves `norm_fixed` for $x$.

## The normalized class

For a norm-zero cocharacter, `tateImage_one` builds the locally constant
cocycle from `one` using `tateAt_cocycle`. Lift the values of the
arithmetic fundamental cocycle to idèles. The tensor evaluation identity
`evalTensor_normZeroCochain` computes the same product as
`Adelic.tateCochain`, since each idèle evaluation agrees after projection
by the geometric diagonal. This supplies all witnesses in
`Adelic.TateImage`, including the norm and normalization conditions.

By `one_map` the middle component in the transfer of `fixedVertex`
is the pushforward of this cocycle. Both other components are trivial.
Consequently `transfer_fixedVertex` identifies its transfer with
`fromFixed` of a Tate image of $x$. Evaluating the character class on
the cycle gives $d(j_*x)$ by `pairing_vertex` and the prescribed
$\kappa(x)$ by `pairing_characterClass` and `Induces`. Equality for all
$x$ proves the restriction formula.
