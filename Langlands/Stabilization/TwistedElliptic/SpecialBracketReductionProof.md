# The cochain calculation for an inner form

`specialBracketReduction` proves the conditional statement in
[`SpecialBracketReduction`](SpecialBracketReduction.md). Its six hypotheses enter at
different stages. `InnerLawsStatement` gives the algebra of the inner cochains.
`InnerSmallNearOneStatement` and `InnerImageCoversStatement` supply the local control
and the image comparison. The translation argument also uses `TranslateLawsStatement`,
the descent part of `SpecialSpaceStatement`, and the uniqueness of the class in
`TransporterClassStatement`.

Write $\mathbb B=\bar F\otimes_F\mathbb A_F$, $\pi=d_G\circ\pi_G$ and
$\psi(g)=\texttt{D.linearPart}\ g$. We use the diagonal images of geometric points
in $\mathbb B$-points throughout. Write $i:T_{\rm sc}\to C_G$ for `R.tsc` and
$r:T_{\rm sc}\to T$ for `R.r`, and identify $T$ with its image in $L$.
Then $\pi i(v)=r(v)$. Denote the unique lifted conjugation by $h$ by $\tau_h$.
In Lean the proof uses witnesses to the conjugation relation and compares them
by uniqueness.

## The graph of abelianization

Factor $\psi(g)=\pi(X)t$ and choose a locally constant lift $U_\sigma$ of
$u_\sigma$ modulo the centre. Such a lift is obtained by choosing a lift once for
each value of $u$. For **any** such choices, `exists_cycle_of_lift` forms
$$
 E_\sigma=(U_\sigma\,\sigma(X))^{-1}X\tau_t(U_\sigma).
$$
The descent equation $\psi(g)u_\sigma=u_\sigma\sigma(\psi(g))$ still holds
with $u_\sigma$ replaced by $\pi(U_\sigma)$ since their ratio is central.
Projecting $E_\sigma$ now gives $\sigma(t)t^{-1}$. The inverse image property
of $T_{\rm sc}$ supplies $w_\sigma$ with $i(w_\sigma)=E_\sigma$. Thus
$$
 X\tau_t(U_\sigma)=U_\sigma\,\sigma(X)i(w_\sigma),\qquad
 \sigma(t)=r(w_\sigma)t .
$$
The orbit map $\sigma\mapsto\sigma(X)$ is locally constant by
`AdelicCoefficient.exists_open_fix` and `AdelicCoefficient.isLocallyConstant_orbit`.
Hence $E$ is locally constant, and injectivity of $i$ gives the same for $w$.

The defect $U_\sigma\sigma(U_\rho)U_{\sigma\rho}^{-1}$ is central by
`isCentralPoint_defect`. Lifted conjugation fixes this defect. Also
$\tau_{\sigma(t)}=\operatorname{Int}(i(w_\sigma))\circ\tau_t$.
Apply $\sigma$ to the first equation for $\rho$ and use these facts to compare
with the equation for $\sigma\rho$. Cancelling the defect and using injectivity
of $i$ gives $\sigma(w_\rho)w_\sigma=w_{\sigma\rho}$. This verifies the remaining
cycle condition for $(1,w,t)$.

For `hasInnerAb_unique`, a second factorization gives
$X'^{-1}X=i(v)$ with $r(v)=t't^{-1}$. The ratio $U_\sigma^{-1}U'_\sigma$ is
central. Comparing the two equations for $X$ and $X'$ and cancelling this
ratio gives $w'_\sigma=w_\sigma\,\sigma(v)/v$. The quotient of the triples
is precisely the boundary given by $(1,v)$.

For `hasInnerAb_mul` we can therefore recompute the second class using the
first lift $U$. The group isomorphism defining the linear part gives
$\psi(gg')=\psi(g)\psi(g')$ after the origin cancels. The product has data
$$
 \bigl(X\tau_t(X'),\ tt',\ ww',\ U\bigr).
$$
Indeed, apply $\tau_t$ to the equation for $X'$, use that it fixes $i(w'_\sigma)$,
and replace $\sigma(\tau_t(X'))$ by
$i(w_\sigma)\tau_t(\sigma(X'))i(w_\sigma)^{-1}$. The resulting equation is
the one for the product. Multiplication of cycles gives the product of classes.
Choosing the unique value for each $g$ now defines a homomorphism $b$.

For continuity at $g_0$, pull a neighbourhood of $b(g_0)$ back by
$s\mapsto b(g_0)\,\texttt{ambientEdge}(s)$. This is a neighbourhood of $1$
because the edge map is continuous for the coinduced group topology.
`SmallNearOne` gives, for all $g$ sufficiently close to $g_0$, an $s$ in this
preimage with $b(g_0^{-1}g)=\texttt{ambientEdge}(s)$. This proves continuity
in `exists_continuous_hom`.

## Detection of the trivial restriction

Write $p=\texttt{ambientToClasses}$. For each ambient class $z$,
`ImageCovers` gives $g,z'$ with `HasInnerAb` for $g,z'$ and $p(z')=p(z)$.
If $\kappa$ matches the trivial character then $\kappa(p(z'))=1$.
This proves $\kappa\in K_1$ by definition (`mem_K₁_of_innerMatches`).

## Right translation

Choose a representative $x$ of $a$ in an enlargement $P$. Put
$x'=xj(\psi(g))$. The descent equation for $\psi(g)$ leaves the discrepancy
unchanged, so $x'$ is admissible. By `Descent` it represents an element of the
special space. Multiplication on the right preserves the quotient relation
since the common factor cancels. The class of $x'$ therefore satisfies
`RightTranslate` for every representative of $a$ and is its unique solution.

To compute its relative class, let $A$ be a factorization for $x$ representing
$c$ with cochains $d,w$. Write $\Pi=j\circ\pi$, $x=\Pi(X)t$, now using $t$
for the enlarged torus point in $H$, and write $\lambda$ for `R.lift`.
For fixed $\sigma$, put $C=\Pi(\lambda(k_\sigma))$, $W=\Pi(i(w_\sigma))$,
$B$ and $Z$ equal to the constant images of $b_\sigma$ and $z_\sigma$,
and $S$ equal to the stable torus image of $s_\sigma$. The residual element is
$R_\sigma=BSZ^{-1}$. The projected ambient equation and discrepancy equation give
$$
\begin{aligned}
 \Pi(X)t\Pi(U_\sigma)t^{-1}
   &= C R_\sigma \sigma(\Pi(X))R_\sigma^{-1}W,\\
 \Pi(X)t\Pi(U_\sigma)Z\,\sigma(x)^{-1}
   &= BCS .
\end{aligned}
$$
Since $Z$ is central and $B$ commutes with $C$, the second right hand side is
$C R_\sigma Z$. Substitution and cancellation give
$R_\sigma\sigma(t)=Wt$ (`key_identity` and `residual_mul_action`).

The cochain $U$ of $A$ is an inner lift. Recompute the class of $g$ with this
lift and data $X_g,t_g,w_g$, and put $Y=\tau_t(X_g)$ using lifted conjugation
in the enlargement. `represents_translate` replaces $X,t$ by
$XY,t\,\mathrm{incl}(t_g)$ and keeps the discrepancy data. The stable equation
is unchanged. The residual identity gives
$$
 \tau_{R_\sigma}(\sigma(Y))
 = i(w_\sigma)\tau_t(\sigma(X_g))i(w_\sigma)^{-1}.
$$
Applying $\tau_t$ to the equation for $X_g$ and using compatibility through
$j$ now gives the new ambient equation with cochain $ww_g$. The triple for
$d,ww_g$ is the product of the old triple and the projected ambient cycle,
using `P.v_spec` in the last component. It therefore represents $c\,p(b(g))$.

Finally `classOf_translate` takes $c$ to be the class supplied by descent for
$a$. Descent also identifies $x'$ as a transporter for the new endpoint and
supplies a factorization representing the class of the translate. Uniqueness
for this same transporter identifies that class with $c\,p(b(g))$.
