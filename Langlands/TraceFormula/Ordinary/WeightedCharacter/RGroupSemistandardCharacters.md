# Central Schwartz traces of semistandard inductions

`SemistandardCharactersStatement` applies the expansion and inversion of
Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993), §2,
pp. 87–88, (2.3)–(2.4), to normalized induction from a semistandard
parabolic $P=MU$. It combines `SemistandardSchwartzStatement` with
`SchwartzStatement` and `SchwartzCharactersStatement`. It takes the
intertwining basis and packet as inputs.

Let $G$ be connected reductive over a nonarchimedean local field. Fix a
maximal split torus, a generic cocharacter and a special vertex compact
open subgroup $K$ with minimal Iwasawa decomposition. Take an irreducible
admissible representation $\pi$ of $M$ square integrable modulo a central
subgroup for the given quotient Haar measure. Every closed central subgroup
$Z$ of $G$ lies in $M$. Suppose $\pi$ acts on $Z$ by the unitary character
$\zeta$. Use Haar measures on $G$ and $Z$, the latter regular and right
invariant, with a compatible quotient measure on $Z\backslash G$. The
`CentralSchwartz` space uses $\Xi_K$ and the infimum over $Z$ of the
rational height of a closed matrix embedding.

Complete the induction in any invariant positive form. Take a finite group
$E$, a subgroup $D$ and a character $\chi$ of $D$. Assume an
`IntertwiningBasis` $R$ on this completion for $(E,D,\chi)$. In particular,
$D$ is central and acts by $\chi^{-1}$. For each `Packet` $q$ for this
basis the statement gives `Packet.HasSchwartzCharacters`.

* Each constituent $q_a$ has central character $\zeta$. Here $a$ runs
  over the irreducible labels of $E$ with character $\chi$ on $D$.
* For a Schwartz test $f$ and any continuous compactly supported $F$
  with `CentralLift.project` equal to $f$, the operators on the right
  below are trace class. These identities uniquely characterize continuous
  linear functionals $L_r$ and $\theta_a$ on the full Schwartz space,
  where $I(F)$ denotes the integrated action on the whole completion.
  $$
     L_r(f)=\operatorname{tr}(R(r)I(F)),\qquad
     \theta_a(f)=\operatorname{tr}(q_a(F)).
  $$
* The inverse transform is
  $$
     \theta_a=|E|^{-1}\sum_{r\in E}\operatorname{tr}(a(r))L_r.
  $$
* Write $p_\Theta$ for projection modulo the common kernel of a family
  of continuous linear functionals $\Theta$ indexed by $B$. If $j$ maps
  the labels into $B$ and $\Theta_{j(a)}$ gives the indicated constituent
  character on compact lifts, then
  $$
    L_r=\operatorname{virtualEval}_\Theta
       \left(\sum_a\operatorname{tr}(a(r^{-1}))[j(a)]\right)\circ p_\Theta.
  $$
  This holds on all tests. The conclusion includes the packet family
  $\theta$ with $j$ the identity and also allows a larger ambient family.

Only the compact lift identities use operator traces. No trace class
assumption on an integrated operator for an arbitrary Schwartz test is
needed.
