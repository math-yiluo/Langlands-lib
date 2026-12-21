# Schwartz tests on two archimedean factors

Arthur, *A stable trace formula III*, §6, p. 74 of the retained PDF,
uses two copies of a local field, the central character
$\zeta\times\zeta^{-1}$ and the function $f_1\otimes\overline{f_2}$.
`archSchwartzProduct` implements the archimedean product in the more
general setting of two groups $G,H$, with central subgroups $Z,Y$,
characters $\zeta,\eta$ and separate real reductive quotient realizations.
These data and the inverse equivariance convention have the same meaning
as in `Ordinary.Archimedean` and Arthur, *A stable trace formula I*, §1,
pp. 13–14. The seminorms extend the mixed derivative convention in Knapp,
*Representation Theory of Semisimple Groups* (1986), p. 450.

## Joint smoothness and invariant derivatives

`ArchProduct.smooth` is the space of jointly smooth complex functions on
the product manifold in exponential charts. For pairs $p,q$ of left and
right Lie algebra words, `ArchProduct.mixed` applies $D_q$ in the second
variable and then $D_p$ in the first. The two families of invariant fields
come from the two summands of the product Lie algebra.

To see that differentiation in one factor preserves joint smoothness,
compose with a smooth family of curves such as
$((x,y),t)\mapsto (x\exp(tX),y)$. Differentiate in the real parameter
at zero using the smooth dependence of the manifold derivative, in vector
space coordinates for the parameter and the value. Evaluation on $1$
gives the desired derivative. Induction on the words gives smoothness
for the first factor, and exchanging variables gives it for the second.

On a tensor, the unused factor acts as a constant scalar on every slice.
Linearity of the one-variable differential operator therefore proves
`mixed_tensor`. Conjugation commutes with each real curve derivative,
so induction also gives `Arch.mixed_conjugate`.

## Product topology and tensor maps

Write $\Xi,\sigma$ and $\Psi,\tau$ for the two pairs of quotient weights
pulled back to the groups. The carrier consists of all jointly smooth
$(\zeta\times\eta)^{-1}$-equivariant functions $F$ with finite seminorms

$$
  \sup_{x,y}|D_p D_q F(x,y)|
     \,\Xi(x)^{-1}(1+\sigma(x))^r
     \,\Psi(y)^{-1}(1+\tau(y))^s
     \qquad (r,s\geq0).
$$

The definition allows independent powers. For nonnegative lengths this
is equivalent to using powers of $1+\sigma(x)+\tau(y)$, since the latter
base is bounded above by $(1+\sigma(x))(1+\tau(y))$, and each individual
base is bounded above by the sum base. `ArchProduct.withSeminorms` proves
that these seminorms generate the topology on the tests.

`ArchProduct.bound_tensor` separates the extended nonnegative supremum by
distributing multiplication over the two suprema. This gives finiteness
and the exact formula

$$
 \nu_{(p,r),(q,s)}(f\otimes g)=\nu_{p,r}(f)\nu_{q,s}(g)
$$

for the real seminorms. The central law follows from
`IsEquivariant.tensor`. The formula gives continuity of each output
seminorm composed with `archSchwartzTensor`. It proves continuity of the
map at the origin and at pairs with one entry zero by the description of
zero neighborhoods. Biadditivity then gives joint continuity everywhere.

`archSchwartzConj` reverses the character, preserves the seminorms and is
continuous. Composing in the second variable gives the continuous
`archSchwartzTensorConj` on two copies with
$F(x,y)=f_1(x)\overline{f_2(y)}$. The construction puts this function
in the full product space. It makes no assumption about density of the
span of pure tensors.
