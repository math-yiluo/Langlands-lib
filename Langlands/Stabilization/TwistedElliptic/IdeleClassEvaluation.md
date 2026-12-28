# Evaluation of idele classes tensor cocharacters

Let $F$ be a number field, $U$ a commutative group scheme over $F$, and
$F\subseteq E\subseteq\overline F$ a number field with $U_E$ split. Write
$C_E$ for the idele class group of $E$, as the representation
`relativeIdeleClassRepresentation F E` of $\operatorname{Gal}(E/F)$, and
$X_E$ for the cocharacter lattice of $U_E$, as the representation
`TorusPointsTensorGalois.latticeRepresentation F E U`, both over the lifted
integers.

**The pairing.** `ideleClassValue U E x` (`IdeleValueAlgebra`) is a
homomorphism $C_E\to$ `Classes U` for each cocharacter $x$. Since $U_E$ is split,
`ideleClassValue_add` shows that it is additive in $x$, by induction on idele
class representatives from `ideleValue_add`. `evalPairing` is the resulting
biadditive pairing $C_E\times X_E\to$ `Classes U`, written additively.
`tensorValue` is its linearization
$$C_E\otimes X_E\longrightarrow \mathrm{Classes}\ U,$$
obtained from `TensorProduct.liftAddHom`. Scalars of the lifted integers act
through the underlying integers on both factors, so the pairing is balanced.
On pure tensors, `tensorValue_tmul` gives the idele value of the cocharacter at
any idele representing the class.

**Equivariance.** Let $\sigma\in\operatorname{Gal}(E/F)$ and
$s\in\operatorname{Gal}(\overline F/F)$ with $s|_E=\sigma$, in the form
$s(\iota e)=\iota(\sigma e)$. `tensorValue_rho` shows that the evaluation of
$\sigma\cdot w$ for the diagonal action on $C_E\otimes X_E$ is $s$ applied to the
evaluation of $w$, with $s$ acting on `Classes U` by `classAction`. On a pure
tensor $[b]\otimes x$ this is `ideleValue_semilinear`. Here $\sigma[b]=[\sigma b]$
by `relativeIdeleClassRepresentation_apply_mk`, and $\sigma$ acts on $X_E$ by
`cocharacterLattice.galoisRepresentation`. The general case follows by additivity.

**The Tate cochain.** Let $a$ be a normalized 2-cocycle with values in $C_E$ and
$b$ a lift of $a$ to ideles, $[b(p)]=a(p)$. `tensorValue_normZero` shows that
$$\mathrm{tensorValue}\big(z_{a,x}(g)\big)=\prod_{t}\mathrm{value}_E\big((gt)x,\ b(g,t)\big)
=\texttt{tateCochain U E x b g}.$$
Here $z_{a,x}(g)=\sum_t a(g,t)\otimes(gt)x$ is `Tate.normZeroCochain` of the
additive cocycle `NormalizedTwoCocycle.toCocycle₂ a`. Each summand evaluates to
the idele value at the lift $b(g,t)$, and a sum of values written additively is
the product of the values.
