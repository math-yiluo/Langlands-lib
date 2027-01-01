# The Schwartz character expansion from the inducing stabilizer

`WeylCharactersStatement` combines `WeylSplittingStatement` and
`SemistandardCharactersStatement` to obtain the trace formula for each
packet from the scalar quotient of the inducing stabilizer. The finite
character expansion and its inverse follow the conventions of Arthur,
*On elliptic tempered characters*, Acta Math. 171 (1993), §2, (2.3)–(2.4).

Take a connected reductive group over a nonarchimedean local field,
a maximal split torus, a generic cocharacter and a special vertex compact
open subgroup $K$ with the minimal Iwasawa decomposition. Choose split
components for the semistandard Levis. Use `sourceQuotientHaar` for each
Levi modulo its split center, `CompactData.atMinimalIwasawa` at $K$ and
`rationalSemistandardModularNormalization` for normalized induction.

Weyl comparison data exist. For any such data and any index consisting of
a semistandard parabolic and a discrete-series unitary twist orbit, there
are compact lifts of the Weyl classes that work for all representatives
$A$ of the orbit. Each $A$ is unitarizable, its smooth normalized induction
is nonzero and admissible, and the stabilizer $W$ of its class carries the
multiplication from the normalizer. Each invariant positive form on $A$
gives the compact probability form on the induction. There is a projective
isometric action $U$ of $W$ by self-intertwiners whose coefficient tensor
action realizes the Fourier comparisons transported back to $A$.

`HasSplittingCharacters` gives the following conclusions for this action.
Write $R$ for $W$ modulo the subgroup acting by scalars. There exist
identity-preserving sections $t$ of the quotient map. For each $t$,
$U(t(r))$ are linearly independent and have a multiplier $\eta$ with
$U(t(rs))=\eta(r,s)U(t(r))U(t(s))$. A finite central splitting cover
exists. For every such cover $p:E\to R$ with splitting function $\xi$ in
the indicated universe, the smooth operators
$$
  D(e)=\xi(e)^{-1}U(t(p(e)))
$$
satisfy `SmoothBasis`. Their extensions $T(e)$ to the completion are
isometries and satisfy `IntertwiningBasis`. They give a packet of pairwise
inequivalent irreducible unitary classes $q_a$, indexed by irreducible
classes $a$ of $E$ with kernel character $\xi|_{\ker p}$.

Every closed central subgroup $Z$ of the ambient group lies in the Levi.
For every unitary character $\zeta$ by which $Z$ acts on $A$, these same
$q_a$ satisfy `Packet.HasSchwartzCharacters` and have character $\zeta$
on $Z$. Use $\Xi_K$, the central infimum of the rational height of any
closed matrix embedding, Haar measures on the group and $Z$ with the
latter regular and right invariant, and a compatible quotient measure.
The continuous traces $L_e$ and $\theta_a$ are uniquely specified on
compact lifts $F$ of Schwartz tests $f$ by the trace class formulas
$$
 L_e(f)=\operatorname{tr}(T(e)I(F)),\qquad
 \theta_a(f)=\operatorname{tr}(q_a(F)),
$$
where $I$ denotes the completed induction. On all central Schwartz tests
$\theta_a=|E|^{-1}\sum_e \operatorname{tr}(a(e))L_e$ and $L_e$ is the
pullback of evaluation on $\sum_a\operatorname{tr}(a(e^{-1}))[a]$ on the
packet quotient. The same evaluation formula holds after mapping the labels
into any family of continuous traces agreeing on compact lifts.

The group used here is the scalar quotient. The statement makes no choice
of subgroup complement in $W$ or further normalization of the projective
action beyond the given Fourier comparisons and splitting.
