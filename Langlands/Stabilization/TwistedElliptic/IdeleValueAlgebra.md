# Algebra of the idele value of a cocharacter

Let $F$ be a number field, $U$ a commutative group scheme over $F$, and $E$ a
number field with $F\subseteq E\subseteq\overline F$. For a cocharacter $x$ of
$U_E$ and an idele $b$ of $E$, `ideleValue U E x b`
(`Langlands.Stabilization.TwistedElliptic.GeometricCharacter`) reads $b$ as a
unit of $E\otimes_F\mathbb A_F$ through `numberFieldAdeleTensorEquiv`,
evaluates $x$ there, extends the first tensor factor along
$E\to\overline F$, and projects to the adelic classes
$U(\overline F\otimes_F\mathbb A_F)/U(\overline F)$. This module proves the
algebraic properties of this value.

**In the idele.** `ideleValueHom U E x` is the value as a group homomorphism
$\mathbb I_E\to$ `Classes U`, a composite of homomorphisms equal to
`ideleValue` by definition (`ideleValueHom_apply`). Hence `ideleValue_mul` and
`ideleValue_one`. A principal idele $e\in E^\times$ is the unit $e\otimes 1$,
since the comparison `numberFieldAdeleTensorEquiv` is $E$-linear. By
naturality of cocharacter evaluation (`WeilGm.cocharacterValue_naturality`),
its value is the image of the point $x(e)\in U(E)$. Extended to
$\overline F\otimes_F\mathbb A_F$ this is a diagonal point, so
`ideleValue_principal` shows that the value is trivial. The value therefore
descends to the idele class group: `ideleClassValue U E x` on
$C_E=\mathbb I_E/E^\times$, with `ideleClassValue_mk`.

**In the cocharacter.** If $U_E$ is split, `ideleValue_add` gives
$\mathrm{value}(x+y,b)=\mathrm{value}(x,b)\,\mathrm{value}(y,b)$, from
`Coordinates.cocharacterValue_add` over $E\otimes_F\mathbb A_F$.

**Galois semilinearity.** Let $\sigma\in\operatorname{Gal}(E/F)$ and
$s\in\operatorname{Gal}(\overline F/F)$ with $s|_E=\sigma$, in the form
$s(\iota e)=\iota(\sigma e)$ for the embedding $\iota\colon E\to\overline F$.
Then `ideleValue_semilinear` gives
$\mathrm{value}(\sigma x,\sigma b)=s\cdot\mathrm{value}(x,b)$. Here $\sigma b$ is
the arithmetic transport `ideleEquiv σ.toRingEquiv b`, and $s$ acts on
classes by `classAction`. Under `numberFieldAdeleTensorEquiv`, transport by
$\sigma$ is $\sigma\otimes\mathrm{id}$ on $E\otimes_F\mathbb A_F$
(`AdeleGalois.ringEquiv_eq_adeleEquiv` and `AdeleGalois.ringEquiv_tensor`,
checked on pure tensors). `Coordinates.cocharacterValue_semilinear` moves
$\sigma\otimes\mathrm{id}$ through the evaluation, and
$(s\otimes\mathrm{id})\circ(\iota\otimes\mathrm{id})
=(\iota\otimes\mathrm{id})\circ(\sigma\otimes\mathrm{id})$ on pure tensors. On
classes, $s$ acts by $s\otimes\mathrm{id}$ (`classAction_proj`).

**Enlarging the field.** Let $E\subseteq E'\subseteq\overline F$ be a tower
of number fields with compatible scalar towers. `ideleValue_inclusion` shows
that the value at $E'$ of the extended cocharacter
`cocharacterLattice.towerExtension F E E' U x` and the included idele
`ideleInclusion b` equals the value at $E$ of $x$ and $b$. The inclusion of
ideles corresponds to the map $E\otimes_F\mathbb A_F\to E'\otimes_F\mathbb A_F$
induced by $E\subseteq E'$. This is checked on pure tensors with
`adeleInclusion_diagonal` and the composition law `adeleInclusion_trans`.
`Coordinates.cocharacterValue_towerExtension` replaces the extended
cocharacter by $x$ over $E'\otimes_F\mathbb A_F$. Naturality moves the
evaluation back to $E\otimes_F\mathbb A_F$, and the two extensions to
$\overline F\otimes_F\mathbb A_F$ agree by the scalar tower $E\subseteq E'\subseteq\overline F$.

The Galois computation follows `Langlands.Stabilization.Elliptic.TorusTransfer.evaluate_conjugate`,
which is stated for fields in `Type`.
