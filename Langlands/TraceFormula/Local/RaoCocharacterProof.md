# Integrating the diagonal member of a rational triple

`raoCocharacter` proves `RaoCocharacterStatement` using a closed linear
embedding given by `affineLinearEmbeddingStatement`. Differentiate the
embedding and regard the matrices as endomorphisms $H,E,F$ of a coordinate
space. The Lie homomorphism preserves the three bracket identities.
`RaoLie.nilpotent_of_weight_two` applied with $H$ and with $-H$ gives
nilpotence of $E$ and $F$, respectively.

## Integer weights

Write $W$ for the span of the eigenvectors of $H$ of integer weight.
It is stable under $E$ and $F$ as they shift weights by $2$ and $-2$.
The commutator identities give

$$
 EF^{n+1}x=F^{n+1}Ex+(n+1)F^n(H-n)x .
$$

For $Ex=F^{n+1}x=0$, the vector $(H-n)x$ is killed by $E$ and $F^n$.
By induction it lies in the span of vectors killed by $E$ of weights
$0,\ldots,n-1$. On this span $H-n$ is surjective by dividing on each
generator. Subtract a preimage from $x$ to obtain a vector of weight $n$
killed by $E$. Thus $\ker E\subseteq W$ by nilpotence of $F$.

Next assume $Ex\in W$ and $F^{r+1}x\in W$. The same commutator identity
gives $F^r(H-r)x\in W$, and $E(H-r)x\in W$. In an induction on the
power of $F$ this gives $(H-r)x\in W$. To lift $Ex$ into $E(W)$,
put $s_n(x)=F^n E^{n+1}x$. The identity `step_eq` reads

$$
 E F^{n+1} E^{n+1}x
 = s_{n+1}(x)+(n+1)\big(s_n((H-r)x)+(r+n+2)s_n(x)\big).
$$

For $y\in W$ this identity with $r=0$ first gives $s_n(y)\in E(W)$
by induction upwards. For $x$ as above, the left side belongs to $E(W)$,
as does $s_n((H-r)x)$. Descending from a power where $E$ vanishes and
dividing by $(n+1)(r+n+2)$ gives $s_0(x)=Ex\in E(W)$. Subtracting a
preimage in $W$ now reduces to $\ker E$. Nilpotence of $F$ supplies the
power needed at the start of this argument. Descending through the powers
of $E$ therefore gives $W=V$. Choose a basis from the spanning set and
reindex it by the original coordinate indices.

## Factorization through the closed group

Conjugate the embedding by the change of coordinates. The tangent matrix
of the original diagonal member is now $\operatorname{diag}(e_i)$ for
integers $e_i$. For $d(t)=\operatorname{diag}(t^{e_i})$, the identity
$(1+a\varepsilon)^{e_i}=1+e_i a\varepsilon$ shows that $d(1+a\varepsilon)$
is the image of the tangent point $aH$. Every multiplicative tangent
point has this form since its reduction is $1$.

The inverse image of the embedded group along $d$ is represented by the
first projection of the scheme-theoretic intersection. It is closed and
smooth by Cartier's theorem. Its tangent space is full by the preceding
calculation. The smooth closed subgroup criterion for a connected group
therefore identifies this subgroup functor with all of $\mathbb G_m$.
`SubgroupFunctor.IsRepresentedBy.factorHom` gives the desired lift.
Evaluate at $1+\varepsilon$ and cancel the closed embedding to obtain
the stated equality of Lie vectors.
