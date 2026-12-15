# Real twisted character relations in Appendix E

Two different groups carry the twisted character in [A, Appendix E]. In E.1 it is an even special orthogonal group with its pinned outer action. In E.2–E.3 it is the general linear side of twisted endoscopy. This distinction determines where one can start with discrete parameters. For example, a discrete parameter for an endoscopic group need not give one for the ambient general linear group. As [A, p. 195] observes, real $GL_N$ has no discrete parameter for $N>2$.

This note describes the reductions and the comparisons they require. The references at the end identify the versions used. The formulas below specify mathematical inputs and consequences, without asserting that any of these reductions supplies a formal proof of the classification.

## The outer coset of even special orthogonal groups

The target of [A, E.1, pp. 195–197] is [Ar, Theorem 2.2.4, (2.2.17) and part (b)] for discrete real parameters. Write $G=SO_{2n}$, $A=\langle\theta\rangle$ of order two and $G^+=G\rtimes A$. Take the quasi-split group with trivial rigid twist and a Whittaker datum represented by an $A$-stable pair. Use the pinned action on both sides. A smooth compactly supported test $f$ on $G(\mathbb R)$ gives the test $g\theta\mapsto f(g)$ on the nonidentity coset. Transport the Haar measure by this very map.

Let $\phi$ be discrete for the identity component and assume its dual conjugacy class is $A$-stable. The centralizer $S^+_\phi$ in $\widehat G\rtimes A$ then maps onto $A$ with kernel $S_\phi$. Indeed a conjugacy carrying $\theta\phi$ back to $\phi$ supplies a lift of $\theta$. The superscript here denotes the disconnected ambient group as in [A]. In applying [KM, §5.2], one must also descend the refined component labels for the trivial twist through the relevant central kernel. The two uses of a superscript $+$ do not by themselves identify groups.

### The standard image and the two centralizers

Use an orthogonal space of dimension $2n$ with $n=m+1$. `Langlands.Endoscopy.Real.OrthogonalSectionStatement` compares sections for the action through the discriminant character with full orthogonal representations of that determinant. It keeps track of the component of a transporter. This matters even for equivalent standard images. A transporter of determinant $+1$ identifies the special classes, while one of determinant $-1$ identifies one class with the reflection of the other. If both exist, their ratio centralizes the image and has determinant $-1$.

The linear conjugacy problem has an extra step. After transport along a general linear conjugacy there are two invariant nondegenerate symmetric forms on the same representation. `Langlands.Endoscopy.Real.invariant_symmetric_congruence` proves that they are congruent by an operator commuting with the representation. Indeed, the relative endomorphism of the two forms is invertible and self-adjoint. A polynomial square root over $\mathbf C$ still commutes with the action and is self-adjoint, so it realizes the required change of variables.

For a **finite** special centralizer, the full one is finite since the determinant takes only two values. The Cayley argument in `Langlands.Endoscopy.Real.FiniteIsometryCentralizerStatement` would then make every element of the full centralizer an involution or the identity, giving commutativity without choosing a decomposition. This literal finiteness hypothesis deserves attention for $\mathrm{SO}_2$, whose connected complex dual is a torus. Finiteness modulo a central torus alone does not justify the argument.

### Why there is an extension

1. In the full orthogonal group use the isotypic decomposition of the parameter representation with its invariant symmetric pairing. For the discrete situation of [A, pp. 196–197] the displayed factors on multiplicity spaces are orthogonal and symplectic. The action on a block $U\otimes M$ of an automorphism $b$ of $M$ has determinant $\det(b)^{\dim U}$. Thus only odd-dimensional $U$ can contribute a sign. Check this parity when translating the determinant product. Connected symplectic factors give no sign. Taking the determinant kernel leaves the identity component unchanged. On components one obtains an elementary abelian group $C$ with an onto sign $d$ and kernel $C_0$.
2. A character $\rho$ of $C_0$ extends. Choose $t$ of negative sign, so $t^2=1$, and set $\widetilde\rho(ht^i)=\rho(h)e^i$ for $i=0,1$ and $e=\pm1$. The two choices differ by $d$. As a check, in $C=\{\pm1\}^2$ with $d(a,b)=ab$, the nontrivial character of the diagonal has extensions $a$ and $b$.
3. Write $p:D\twoheadrightarrow C$ for the proposed quotient from refined components. For $D_0=p^{-1}(C_0)$, a one-dimensional label of $D_0$ descends precisely when it kills $\ker p$. In that case every extension to $D$ kills the same kernel and factors uniquely through $C$. This identifies both fibres and commutes with twisting through $A$. Applying this observation requires a geometric identification of the kernel and a check that the trivial rigid twist kills all of it. In the occurrence presentation of [A, §1.5], `Langlands.Endoscopy.Packet.evenComparison` identifies the connected quotient with the determinant kernel and tests surjectivity by the existence of an odd-dimensional occurrence. The restriction of a pairing is precomposition with `GoodFamily.evenMap`.
4. Compare the fibres in [KM, (5.2.5), pp. 33–36]. They are defined by **containment on restriction**. Fix an irreducible unitary $\pi$ on the connected side. Suppose that the two extensions of its component label yield inequivalent irreducible unitary representations upstairs, each containing $\pi$ isometrically upon restriction, and that the sign twist exchanges them. This last condition uses equivariance of the correspondence. Then each restriction is irreducible by the sign criterion below. A nonzero isometric inclusion of $\pi$ has closed invariant range, so is onto. Transporting the upstairs action gives an extension on the space of $\pi$, and the operator at $\theta$ implements stability. Schur's lemma makes the transport independent of which isometric inclusion was used.
5. Use the correspondence **after** the twist by $\epsilon_{\widetilde G}$ described after [KM, Lemma 5.2.5]. If the uncorrected construction pairs $R$ with $\widetilde\rho$, the normalized one pairs $R\otimes\epsilon_{\widetilde G}$ with that same label. This multiplies the coset trace by $\epsilon_{\widetilde G}(\theta)$. A simultaneous change of extension on the two sides has a different effect, computed below.

### The sign criterion

Let $H$ have index two in a group $L$, let $\chi$ be its quotient sign, and let $R$ be an irreducible unitary representation of $L$ on a complex Hilbert space. If the restriction to $H$ is reducible, take a nonzero proper closed $H$-invariant subspace $W$. Every $r\notin H$ carries $W$ onto $W^\perp$ by `Langlands.Archimedean.map_eq_orthogonal_of_index_two`. Thus $2P_W-1$, for $P_W$ the orthogonal projection, commutes with $H$ and anticommutes with every $R(r)$ outside $H$. This involution identifies $R$ with $R\otimes\chi$. Conversely, if the restriction is irreducible, any bounded intertwiner to the sign twist commutes with $H$ and is scalar by Schur's lemma. Anticommutation forces that scalar to vanish. This proves the criterion formulated in `Langlands.Archimedean.IndexTwoSignRestrictionStatement` and gives the argument behind `Langlands.Endoscopy.Real.PacketStabilityStatement`.

Given stability, `Langlands.Endoscopy.Real.stableExtensionFibre` proves the comparison on a fixed Hilbert space. Its hypotheses include a finite abelian label group mapping onto the order-two quotient, irreducible unitary representatives upstairs, isometric containment and compatibility with twists up to equivalence. Each label then gives a unique bounded extension of the fixed action, and conversely. For a test admitting the ordinary trace, the weighted twisted trace is unique. The sign criterion itself is proved by `Langlands.Archimedean.indexTwoSignRestriction`. Neither of these results constructs the disconnected correspondence.

### Recognizing the Whittaker extension

Let $\ell$ span the continuous Whittaker functionals on the smooth vectors of a stable generic representation. If $W$ is the extension fixing $\ell$, twisting $W$ by a character $\epsilon$ gives an extension $P$ satisfying $\ell(P(a)v)=\epsilon(a)\ell(v)$. `Langlands.Endoscopy.Real.WhittakerNormalizedExtensionStatement` formulates existence and the converse recognition test for a finite group acting smoothly and preserving the Whittaker pair. Uniqueness of the Whittaker line and stability are hypotheses.

For the sign in [KM, §4.6], a permutation of a finite root set $X$ contributes $(-1)^{|X|-\#\mathrm{orbits}}$, with fixed points counted as orbits. In the type $D_n$ model `Langlands.Endoscopy.Real.OddHeightD`, the final-coordinate flip exchanges $e_i-e_n$ and $e_i+e_n$ exactly for the retained indices with $n-i$ odd. There are $\lfloor n/2\rfloor$ such transpositions. `Langlands.Endoscopy.Real.WhittakerSignStatement` isolates this calculation. Applying it to the normalization requires identifying the positive noncompact imaginary roots for the chosen stable datum and computing how the Duflo extension acts on the Whittaker line.

### Which trace is independent of the choices

Take $s$ above $\theta^{-1}$ in the dual centralizer. In [K, (7.2.1), §7.3] and [KM, (6.1.1), p. 38], the canonical tensor is evaluated at $(g\theta,s^{-1})$. The second factor is the contragredient. For a one-dimensional label it contributes $\widetilde\rho^\vee(s^{-1})=\widetilde\rho(s)$. Twisting both extensions by $\chi$ contributes $\chi(\theta)$ from the real operator and $\chi(\theta)^{-1}$ from the dual operator. Thus the **operator** on the fibre product is unchanged even before taking its trace. In the diagonal example above the two coefficients at $(-1,1)$ are $-1$ and $1$, and the coset operator changes sign too.

With the quasi-split sign $e(G)=1$, the resulting formula for matching tests is

$$
 S\Theta_{\phi'}(f')=\sum_{\pi\in\Pi_\phi(G)}
 \widetilde\rho_\pi(s)\,\Theta_{\widetilde\pi}(f).
$$

There is one summand per connected-group member. Compare [A, (ECR), p. 196]. To use [KM, Theorem 6.1.1] directly on the full group, one would have to compare its matching relation, the component measures and the sum over all extensions. For instance, summing both extensions with unchanged coset measure doubles each contribution. Equation (6.1.1) already uses the coset. In [K, (7.2.1)] the integration variable acts by $x\widetilde\delta x^{-1}$ on a right quotient. Inverting $x$ passes to the left quotient and $x^{-1}\delta\theta(x)$, with quotient measures transported accordingly.

## The tempered comparison for twisted general linear groups

[A, E.2–E.3, pp. 197–199] treats [Ar, Theorem 2.2.1(a), (2.2.2)–(2.2.4)] for real tempered parameters and its unitary analogue. The stable form must have the prescribed pullback to twisted tests and the product property. Its uniqueness requires control of the image of transfer. Keep the following inputs separate.

* [S, Theorem 2.1 and Corollary 2.2, pp. 1925–1926] give existence of geometric transfers for Schwartz and compactly supported smooth tests respectively, with the prescribed central transformation on the auxiliary group. Equality on stable orbital integrals is the relevant equivalence. Compact support here must respect the central quotient. The discussion after the corollary distinguishes the extra issue of preserving finiteness under a maximal compact subgroup.
* [M, Theorem 6.7] writes the stable packet integral on $H_1(\mathbb R)/Z_1(\mathbb R)$ as a sum of twisted characters weighted by spectral transfer factors. To use the proportionality in [A, E.3], identify the packet, intertwiners, measures, geometric factors and the resulting single nonzero coefficient. This evidence alone does not determine that coefficient in the Whittaker normalization. [M] is the 2014 version. [A] cites the 2016 journal edition.
* For parameters outside the square-integrable set, [A] invokes [Ar, beginning of §6.6, Proposition 6.6.1]. The real argument must implement normalized induction, the compatible transfer of constant terms and the lower-degree identities used there. For the simple standard square-integrable case [A, p. 199] points to Arancibia–Mœglin–Renard, Appendix A, and to Clozel for unitary groups. These are source pointers in [A]. Application requires checking the precise standard embedding and all normalizations.

### Why two degrees are used for a product

For $G=G_S\times G_O$ form the stable character as the product of the discrete stable characters on pure tensors. Write $T_\phi=c(\phi)S_\phi$ on twisted tests, where $S_\phi$ includes transfer. [A, Lemma E.3.1] uses two totally real fields of degrees $d,d+1$, $d>1$. In each, one distinguished place realizes $\phi$ and all other real places realize **one common** $\phi_{\rm gen}$ under the chosen identifications. The condition (♭) on p. 198 requires a common sufficiently large scale for the regular infinitesimal characters, together with control of the central characters and identification of parameters. Merely choosing general position independently at each place would lose the argument.

[Ar, Proposition 6.3.1] is used with condition (iii) omitted. The global equality needed is the pullback and factorization of [Ar, Assumption 5.1.1] for these particular globalizations. [Ar, Lemma 5.4.2, pp. 285–286 for the setup and statement] uses a family satisfying Assumption 5.4.1(a)–(c) and induction in smaller degree. Check the family hypotheses, including the exclusion in (b) emphasized in [A], and the restricted trace comparison independently of the same-degree real identity. Deducing the global equality by multiplying the desired local identities would be circular.

At the finite places one needs equality and a nonzero common product on a choice of tests, including the normalized unramified factors away from the exceptional set. At real places choose tests with nonzero stable values. Nonvanishing of a distribution on the endoscopic group alone need not imply nonvanishing on the image of transfer. After these cancellations the two equations are

$$
 c(\phi)c(\phi_{\rm gen})^{d-1}=1,\qquad
 c(\phi)c(\phi_{\rm gen})^{d}=1.
$$

Their quotient gives $c(\phi_{\rm gen})=1$, then $c(\phi)=1$. If the auxiliary scalars differ, already at $d=2$ the values $c(\phi)=1/4$, $c_0=4$, $c_1=2$ satisfy both equations. This is why the common parameter matters.

## Changing the principal L-embedding

In [A, E.4–E.5, pp. 199–202] the letters change roles. Now $G$ is the ambient quasi-split connected reductive group over a local field $F$, with simply connected derived group, and $H$ is the principal endoscopic group. Use a pinned $F$-automorphism $\theta$, a nontrivial additive character and the resulting Whittaker normalization. Assume an L-isomorphism from ${}^LH$ to the endoscopic extension. Proposition E.4.1 compares the identity for a tempered parameter under two choices $\xi,\xi'$ **agreeing on $\widehat H$**. No generalization to arbitrary twisted data is needed.

1. **Centralizer.** Identify $\widehat H=(\widehat G^\theta)^\circ$. [A, Lemma E.5.1] uses a maximal torus of $\widehat H$ whose centralizer in $\widehat G$ is a maximal torus $\widehat T$. On a simple root orbit the sum of pinned vectors is fixed by $\theta$. Centralizing $\widehat H$ forces an element of $\widehat T$ to fix this sum, hence every simple root takes value one. One route to the first step is to put the cocharacter given by the sum of positive coroots inside the connected fixed group. It is invariant by the pinned permutation, and pairing with each simple root gives two. Its regular centralizer is the torus. This route requires comparison of the fixed subgroup with its fixed Lie algebra over $\mathbb C$.
2. **Central cocycle.** Write $\xi(1,\sigma)=(b_\sigma,\sigma)$ and likewise for $b'_\sigma$. The actions of the Weil group on the two dual groups may differ. Conjugation by either image realizes the same automorphism on the common subgroup, so $\alpha_\sigma=b'_\sigma b_\sigma^{-1}$ belongs to its centralizer, hence to $Z(\widehat G)$. It is continuous. Multiplication gives $\alpha_{\sigma\tau}=\alpha_\sigma\,\sigma(\alpha_\tau)$ and $\xi'=\alpha\xi$ on the whole L-group. With $\theta\xi=x\xi x^{-1}$ and $\theta\xi'=y\xi'y^{-1}$ for central $x,y$, put $z=xy^{-1}$. Then $\alpha_\sigma^{-1}\theta(\alpha_\sigma)=z^{-1}\sigma(z)$. This fixes the class, without requiring pointwise invariance of this representative [A, Lemma E.5.2].
3. **Spectral multiplier.** Write $D=G/G_{\rm der}$. Identify $\widehat D$ with $Z(\widehat G)$ using simple connectedness of the derived group. Reciprocity and its functoriality give a $\theta$-invariant character $\chi_\alpha$ on $D(F)$ and its inflation. Extend it to $G(F)\rtimes\langle\theta\rangle$ by giving $\theta$ value one. Packet compatibility with this twist and preservation of the Whittaker functional give a bijection of the stable-under-$\theta$ summands and multiplier $\widetilde\chi_\alpha(\widetilde\delta)$ for their twisted characters. Both compatibility statements are substantive inputs.
4. **Geometric multiplier.** With the same auxiliary tori and $\chi$-data, the cocycle $\eta$ of the torus diagram on [A, p. 201] changes to $\alpha\eta$. The second class in $\Delta_{III}$ uses $\eta^{-1}$. Hence the extra pairing is with $(\alpha^{-1},1)$ from $[Z(\widehat G)\to 1]$. On the other side project $[T_{\rm sc}\xrightarrow{1-\theta}T]$ to $[1\to D]$. The conjugator used for $\widetilde\delta^*$ is in $G_{\rm sc}(\overline F)$, so its image and that of its $\theta$-translate vanish in $D$. This is why $\delta^*$ has the same image as $\delta$ in $D$, even under twisted conjugation. Functoriality of the pairing then gives multiplier $\chi_\alpha(\delta)^{-1}$ for $\Delta_{III}$.

The sign check uses [KS, (5.4.1), (5.5.1)–(5.5.2)] and [A, Appendix F, p. 212]. [K, pp. 26–27] identifies its absolute factor at the trivial twist with [KS, (5.5.2)]. In the conventions of those formulas the Whittaker factors are

$$
 \Delta_A=\epsilon_L(\Delta_I^{\rm new}\Delta_{III})^{-1}\Delta_{II}\Delta_{IV},\qquad
 \Delta_D=\epsilon_L\Delta_I^{\rm new}\Delta_{III}\Delta_{II}^{-1}\Delta_{IV}.
$$

Both use the same $\epsilon_L$. Here the pieces retain the original Tate–Nakayama and Langlands pairing conventions specified in [A, p. 212]. In the Artin factor only $\Delta_{III}$ changes with this embedding. Its reciprocal gives

$$
 \Delta_A[\xi'](\gamma,\widetilde\delta)
 =\widetilde\chi_\alpha(\widetilde\delta)\,\Delta_A[\xi](\gamma,\widetilde\delta).
$$

Thus both sides of the regular character formula acquire the same multiplier. Passage between that formula and the distribution identity needs compatible Weyl integration, local integrability and matching for the chosen measures. In particular the cocycle computation by itself proves neither transfer nor the normalization of the standard identity.

## Retained sources

Locators in the text refer to printed pages and numbered results in the following files. Each digest is SHA-256.

* **A** — Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3, Appendices E and F. `agikms-2410-13504-v3-pdf`, `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* **Ar** — Arthur, *The Endoscopic Classification of Representations. Orthogonal and Symplectic Groups*, §§2.2, 5.1, 5.4, 6.3 and 6.6. `arthur-2013-endoscopic-classification`, `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* **K** — Kaletha, arXiv:2210.02519v2, pp. 26–27 and §§7.2–7.3. `kaletha-disconnected-2210-02519-v2`, `8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`.
* **KM** — Kaletha and Mezo, arXiv:2605.06922v1, §§4.6, 5.2 and 6.1. `kaletha-mezo-2605-06922-v1-pdf`, `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`.
* **S** — Shelstad, *On geometric transfer in real twisted endoscopy*, §2. `shelstad-geometric-transfer-2012-pdf`, `bb761039f921423ff2ee994a65489ec1dd3935179f4109875b397f7721832a4d`.
* **M** — Mezo, *Tempered spectral transfer in the twisted endoscopy of real groups*, 2014 version, Theorem 6.7. `mezo-tempered-spectral-transfer-2014-pdf`, `456012d8a1108939d6d5bf029d7fa263a5936d84fe47468edead73e3947f9d50`.
* **KS** — Kottwitz and Shelstad, arXiv:1201.5658v1, §§5.4–5.5. `kottwitz-shelstad-1201-5658-v1-pdf`, `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`.
