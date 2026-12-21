# Splitting the multiplier of the R-group

The finite central extension and the twist of a projective action follow
Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993), §2,
pp. 86–87, especially (2.2).

## Conventions

In `RGroup.Splitting η E`, the map $p:E\to R$ is a surjective group
homomorphism with central kernel $Z$. The normalized multiplier is a
`CentralTwoCocycle` with values in $\mathbf C^\times$ and trivial action.
The function $\xi$ on $E$ satisfies
\[
  \xi(1)=1,\qquad \xi(xy)=\xi(x)\xi(y)\eta(p(x),p(y)).
\]
The restriction `Splitting.character` is $\chi=\xi|_Z$. In particular
$\xi(zx)=\chi(z)\xi(x)$ by normalization of $\eta$.
`Splitting.opposite` uses $\xi^{-1}$ to split the inverse multiplier
on this same group, for comparison with the dual action.

The carrier $V$ can be any complex module. A `Projective η V` is a function
$U$ into its endomorphisms satisfying $U(1)=1$ and
\[
   U(gh)=\eta(g,h)U(g)U(h).
\]
This convention fixes the sign of the twist. `Linearized V s` consists
of ordinary representations of $E$ on $V$ on which $Z$ acts through
$\chi^{-1}$. Thus the duals of the multiplicity spaces carry $\chi$,
the character used to index the labels in the virtual expansion.

## Statement and scope

`CoverStatement` asks for a finite splitting extension for every such
multiplier on a finite group $R$. The group $E$ can be taken in the
universe of $R$. For **any** finite splitting extension it asserts

* $|\xi(x)|=1$ whenever the multiplier has absolute value one everywhere,
* a bijection on actions on the fixed module given by
  $L(U)(x)=\xi(x)^{-1}U(p(x))$, and
* equality of the two commutants in $\operatorname{End}_{\mathbf C}(V)$.

The norm assertion allows a unitary action to retain unitarity under
the twist. The commutant assertion applies in particular to each operator
of the ambient group commuting with the self-intertwiners. These are
algebraic consequences of the finite splitting construction. This statement
starts with the finite group and multiplier. Constructing them from the
Weyl stabilizer of a representation and decomposing the induced module
are separate questions.
