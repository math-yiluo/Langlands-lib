# Finite cocycles on the simply connected cover of an inner form

Let $F$ be a number field, $B=\overline F\otimes_F\mathbb A_F$, and
$\Delta$ the map on points induced by the first tensor factor. Let $D$
identify $G$ over $\overline F$ with the quasi-split chart $L$, with
inner twisting cochain $u_\sigma$. Let $\rho:H\to L$ be the simply
connected cover of the derived subgroup followed by its inclusion.
Suppose $u_\sigma=\rho(U_\sigma)z_\sigma$ with $z_\sigma$ central. Write

\[
 \alpha_\sigma(h)=\Delta U_\sigma\,\sigma(h)\,(\Delta U_\sigma)^{-1}.
\]

`TwistedInnerForm.inner_finite_coboundary` takes a locally constant map
$m:\operatorname{Gal}(\overline F/F)\to H(B)$ satisfying
$m_{\sigma\tau}=m_\sigma\alpha_\sigma(m_\tau)$. If every $m_\sigma$
specializes to the identity over $\overline F\otimes_F F_w$ at each
infinite place $w$, there is a single $V\in H(B)$ with the same
specializations such that

\[
 m_\sigma=V\alpha_\sigma(V)^{-1}\qquad\text{for every }\sigma.
\]

This is an internal lemma for the ambient cover in the finite-place
variation of transporters in `SpecialObstructionInputs`. The motivation
is the use of finite local abelianization in J.-P. Labesse, *Stable
twisted trace formula, elliptic terms* (2004), Lemma IV.1.4, p. 512,
and the proof on p. 527.

## The ordinary action

First work with a simply connected semisimple group $C$ and the ordinary
Galois action. Put $A_\infty=\prod_{w\mid\infty}F_w$ and let $P$ denote
projection to points over $\overline F\otimes_F A_\infty$. The map $P$
commutes with Galois action, geometric extension and extension of adelic
points. In `proj_eq_one`, equality after every infinite specialization
detects equality with the identity after $P$. Indeed, apply the coordinate
algebra of the affine group and use the isomorphism `Algebra.TensorProduct.piRight`
for the finite product of completions. The composite with each evaluation
agrees on pure tensors with the given specialization.

By `Adelic.crossedRealization` there are $v\in C(B)$ and geometric
points $c_\sigma$ with

\[
 \Delta c_\sigma=v m_\sigma\sigma(v)^{-1}.
\]

Projecting gives $\Delta_\infty c_\sigma=g\sigma(g)^{-1}$ for $g=P(v)$.
The lemma `split_arch` adapts the Hasse argument in `CriterionHasse` to
$A_\infty$. Choose a finite Galois extension supporting $g$. Injectivity
of $\Delta_\infty$ gives the cocycle law and triviality on the subgroup
fixing the extension. The finite recovery lemmas of `FirstObstructionHasse`
give a finite-level cocycle and its trivialization over the tensor product
with $A_\infty$. Evaluation gives local triviality at every real place.
For a simply connected group this gives local triviality everywhere.
The simply connected Galois Hasse kernel theorem gives a geometric
trivialization, and fixed-point descent gives the remaining factor. Thus

\[
 g=\Delta_\infty x\,\operatorname{ext}_\infty y,
 \qquad x\in C(\overline F),\quad y\in C(A_\infty).
\]

Extend $y$ to an adelic point $y'$ by the identity at the finite places.
Set $b=\Delta x\,\operatorname{ext} y'$. Then $P(b)=P(v)$, and
$b\sigma(b)^{-1}=\Delta(x\sigma(x)^{-1})$. Projecting this last identity
and using injectivity of $\Delta_\infty$ gives $x\sigma(x)^{-1}=c_\sigma$.
Consequently $v^{-1}b$ has trivial infinite projection and coboundary $m$.

## Transfer through the chart

Take $C$ to be the simply connected derived cover on the original side.
Lift the chart to an isomorphism $e:C_{\overline F}\simeq H_{\overline F}$.
As in `TwistedInnerForm.inner_hasse`, compare Galois conjugates after
mapping to $L$. The central factors $z_\sigma$ cancel, and `HasseChart.galConj_eq`
lifts the comparison through the finite map $\rho$. Thus `HasseChart.wideIso`
intertwines the ordinary action with $\alpha$. Naturality of the affine
base-change equivalence shows that both $e$ and its inverse preserve
equality after each specialization. Pulling $m$ back along the inverse
therefore gives a locally constant ordinary cocycle trivial at infinity.
Transporting its trivializing point forward proves the assertion.
