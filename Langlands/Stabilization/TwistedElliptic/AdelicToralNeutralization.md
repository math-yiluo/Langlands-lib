# Neutralization of toral defects over the finite adeles

`AdelicToralNeutralizationStatement` isolates a degree-two problem for a
simply connected semisimple group. It is an internal formulation motivated
by the stable equation of [ObstructionClass](ObstructionClass.md) and the
finite-place change of transporter in [SpecialObstructionInputs](SpecialObstructionInputs.md).
Labesse, *Stable twisted trace formula, elliptic terms* (2004), Lemma IV.1.4,
p. 512, and the proof of Proposition V.3.1, p. 527, motivate the local and
adelic aspects of that change. The assertion here applies independently
of twisted spaces and includes the assembly of cochains. This module
states it without proof.

Let $F$ be a number field, $B=\bar F\otimes_F\mathbb A_F$ and
$\Gamma=\operatorname{Gal}(\bar F/F)$. Let $j:T\hookrightarrow C$ be a
maximal torus of a simply connected semisimple group over $F$. Let
$\pi:C\to H$ be a homomorphism to a connected reductive group. Fix a
subgroup functor $I$ of $H$ containing the image of $\pi$ and write
$Z=Z_H(I)$. Assume that $\pi^{-1}(Z)$ is central in $C$ on all tests.

Take locally constant cochains $s:\Gamma\to I(B)$ and
$d:\Gamma^2\to T(B)$. Each $s_\sigma$ lifts modulo $Z$ to $T$ on some
fppf cover of $\operatorname{Spec} B$. Conjugation by such a lift in $C$
gives the action denoted by ${}^{s_\sigma}(-)$, expressed in Lean by
`LiftedConjugation`. The condition on $\pi^{-1}(Z)$ ensures independence
of the lift. Assume $d$ is a two-cocycle and for each $\sigma,\tau$ some
$m\in Z(B)$ satisfies
$$
 \pi j(d_{\sigma,\tau})s_{\sigma\tau}
   =m s_\sigma\sigma(s_\tau).
$$
Thus the conjugations compose with the defect given by $j(d)$.

Given a locally constant $k_0:\Gamma\to C(B)$ satisfying
$$
 k_\sigma\,{}^{s_\sigma}\sigma(k_\tau)\,j(d_{\sigma,\tau})=k_{\sigma\tau}
$$
for $k=k_0$ after every specialization to $\bar F\otimes_F F_v$ at
infinite places, the conclusion asks for a locally constant solution $k$
over $B$ with the same infinite specializations as $k_0$. The premise
uses a lifted conjugate over $B$ and only tests the displayed equality
after specialization.

The sign can be seen by working where lifts $t_\sigma$ of $s_\sigma$ in
$T$ are available and using the Galois translates of these lifts. For
$n_\sigma=k_\sigma j(t_\sigma)$ the equation becomes
$$
 n_\sigma\sigma(n_\tau)n_{\sigma\tau}^{-1}
 = j\big(t_\sigma\sigma(t_\tau)t_{\sigma\tau}^{-1}d_{\sigma,\tau}^{-1}\big).
$$
Indeed the expression inside $j$ maps into $Z$ under $\pi j$ by the
compatibility equation, since the lift errors centralize the image of
$\pi$. Centrality then allows this factor to pass through $k_{\sigma\tau}$.
This calculation explains why one expects a local problem about central
two-cocycles. No global lifts $t_\sigma$ are assumed.
