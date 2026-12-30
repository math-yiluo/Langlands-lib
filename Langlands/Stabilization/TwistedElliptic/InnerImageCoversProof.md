# The ambient image modulo relative classes for an inner form

`innerImageCovers` proves `InnerImageCoversStatement`, the image assertion
in `SpecialBracketReduction`. For any ambient class, it constructs an adelic
point of the original group and a class related to it by `HasInnerAb` with
the same image under `ambientToClasses`. This is the step in the special
bracket calculation where passing to relative classes removes a global
correction. The proof implements the obstruction argument described in the
mathematical origin of `SpecialBracketReduction`, using the lifted
conjugation laws from `InnerLawsProof`.

## A crossed cocycle

Let $p:C\to L$ be the map from the simply connected derived cover of the
quasi-split group. Use geometric adelic points throughout, writing $\Delta$
for the diagonal map on geometric points. Represent the given class by
$(1,w,t)$. The first component is forced because its coefficient group is
trivial. Write $T$ for the image of $t$ in $L$, and $W_\sigma$ for the image
of $w_\sigma$ in $C$. The cycle equations give
$$\sigma(W_\tau) W_\sigma=W_{\sigma\tau},\qquad
\sigma(T)=p(W_\sigma)T.$$
Choose a locally constant lift $U_\sigma$ of the inner cochain $u_\sigma$
modulo the center, as in `exists_isInnerLift`. Suppress $\Delta$ on these
cochains. Write $Y(a)$ for the lifted conjugate of $\Delta(a)$ by $T$.
Define
$$m_\sigma=Y(U_\sigma)W_\sigma^{-1}U_\sigma^{-1}.$$
This is locally constant because $U$ and $w$ are. With $\sigma^*$ denoting
Galois action followed by conjugation by $U_\sigma$ on $C$ or by $u_\sigma$
on $L$, the projection formula gives $p(m_\sigma)=T\,\sigma^*(T)^{-1}$.

To check the crossed identity, put
$e=U_\sigma\sigma(U_\tau)U_{\sigma\tau}^{-1}$, which is central by
`isCentralPoint_defect`. Compatibility of lifted conjugation with Galois
action and the equation for $\sigma(T)$ give
$$\sigma(Y(U_\tau))=W_\sigma Y(\sigma(U_\tau))W_\sigma^{-1}.$$
By multiplicativity and invariance of central points,
$Y(U_\sigma)Y(\sigma(U_\tau))=eY(U_{\sigma\tau})$. Substitution and the
cycle equation for $W$ give
$m_\sigma\sigma^*(m_\tau)=e m_{\sigma\tau}e^{-1}=m_{\sigma\tau}$.

## Recovering the inner abelianization

Apply `InnerImage.central_correction` to obtain $X$ on the cover, an adelic
point $g$ of the original group, and central geometric points $z$ and
$c_\sigma$ such that
$$p(X)T=\Delta(z)\psi(g),\qquad
X m_\sigma\sigma^*(X)^{-1}=\Delta(c_\sigma),$$
where $\psi(g)$ denotes `D.linearPart g`. Choose a geometric point $s$ of
the maximal torus mapping to $z$ and put $t'=\Delta(s)^{-1}t$. Then
$\psi(g)=p(X)T'$ with $T'$ the image of $t'$. By `exists_cycle_of_lift` this
factorization yields a cycle $(1,w',t')$ satisfying `HasInnerAb`. Central
translation from $T$ to $T'$ preserves the lifted action by
`TransporterConcrete.lifted_neutral`. Its uniqueness thus gives the precise
relation
$$X Y(U_\sigma)=U_\sigma\sigma(X)W'_\sigma.$$
Substitute this into the second correction equation and set
$A_\sigma=U_\sigma\sigma(X)$. Then
$$W'_\sigma W_\sigma^{-1}
=A_\sigma^{-1}\Delta(c_\sigma)A_\sigma
=\Delta(c_\sigma),$$
where the last equality uses centrality.

Since the covering torus is a closed subgroup, the lemma
`RationalGeometric.diagonal_of_map` shows that $w'_\sigma w_\sigma^{-1}$ is
diagonal already in that torus. The other ratio $t't^{-1}$ is diagonal by
construction. Thus the two cycles agree componentwise after projection to
adelic classes, including after the map induced by `R.v` on the last term.
Taking total cohomology classes gives the required equality.
