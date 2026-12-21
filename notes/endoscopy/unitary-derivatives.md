# Untwisted derivatives in AGIKMS Remark C.4.6 and §7

The last sentence on p. 177 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (AGIKMS v3) assigns a coefficient to **one irreducible tempered member**. A useful way to test it is to calculate the derivative of the whole induction first. At a split first step the two summands must share that coefficient. The distinction matters even when the residual representation is unique.

This note separates the multiplicity on an induced representation from the multiplicity on one of its irreducible summands. The rank-one test uses a concrete Jacquet calculation and a separate packet-induction argument. The final sections trace which parts of the remark enter §7.

## Conventions and hypotheses

* Work over a nonarchimedean local field of characteristic zero. Take the quasi-split groups and normalized induction and Jacquet functors of §§1.1–3, pp. 16–18, and §C.1, pp. 165–167. In the symplectic example $E=F$. The restriction to odd residue characteristic is harmless for the conditional test.
* Hypothesis C.0.1 on p. 164 repeats Hypothesis 5.1.1 on p. 97. It assumes tempered packets with the two endoscopic character relations for all quasi-split classical groups up to the given standard dimension. Section 7 continues §6 (p. 119). Hypothesis 6.1.1 on p. 103 assumes both character relations and (A-LIR) for the tempered parameters of $G$ and all Arthur parameters of groups of strictly smaller standard dimension. Keep these hypotheses separate from the calculation in the positive cone of the Grothendieck group.
* Fix a unitary supercuspidal $\rho$ of $\mathrm{GL}_d(E)$. Write $A v=\rho\rtimes v$, $D=D_\rho$ and $P=\rho\oplus{}^c\rho^\vee$ with length-one blocks. Definition C.2.1 on p. 167 extracts the coefficient of $\rho$ in the semisimplified normalized Jacquet module, with multiplicities. The divided derivative is $D^{(k)}=D^k/k!$. Highest means nonzero at $k$ and zero at $k+1$. In particular $D^{(0)}$ is the identity.

Remark C.4.6, pp. 176–177, concerns $\phi=\phi_r\oplus kP$ with no further pair in $\phi_r$. It discusses an embedding, the residual packet member $r$ specified by restriction of the pairing, and finally a coefficient $m$ in $D^{(k)}[\pi]=m[r]$. For $\rho\simeq{}^c\rho^\vee$ it gives $m=2^k$, and otherwise $m=1$. Uniqueness of $r$ specifies support and leaves the number of copies open.

The references there are Arthur, Proposition 2.4.3, pp. 102–105, and Mok, Proposition 3.4.4, pp. 74–76. They concern packets and pairings for parameters outside the discrete set, assuming the requisite results for proper Levis. Mok also assumes existence of the indicated linear forms. See the packet inductions (2.4.12)–(2.4.13) and (3.4.18)–(3.4.19), and the ensuing character identities. A decomposition of an induced packet does not specify the length of the $\rho$-part of the Jacquet module of each member. Neither proposition states that length.

## Where the factor of two enters

In the positive cone suppose $DA=AD+c\,\mathrm{id}$. For the unitary line this is the specialization of the Jacquet formula of Theorem C.1.1, pp. 166–167. The external cuspidal block can supply $\rho$ directly or via ${}^c\rho^\vee$, and the residual representation supplies the $AD$ term. Thus take $c=2$ in the conjugate-self-dual case and $c=1$ otherwise. Let $D[r]=0$. Induction gives

$$
D A^j=A^j D+jc A^{j-1}\quad(j\ge1),\qquad
D^k A^k[r]=k!c^k[r],\qquad D^{k+1} A^k[r]=0.
$$

Suppose $[p]\le A[r]$ and $[r]\le D[p]$, the latter for instance by reciprocity for an embedding. Positivity gives $[r]\le D[p]\le c[r]$, hence $D[p]=a[r]$ with $1\le a\le c$. For $k\ge1$, commuting $D$ through the remaining inductions gives

$$
D^k A^{k-1}[p]=k!c^{k-1}a[r],\qquad D^{k+1} A^{k-1}[p]=0.
$$

Indeed, if $D^j v=j!m[r]$, then $D^{j+1}v=0$ and $D^{j+1}Av=(j+1)cD^jv$. This also explains why dividing by $k!$ cannot remove a factor of two at the first step.

| First induction | Additional hypothesis | Divided coefficient at $k\ge1$ |
| --- | --- | --- |
| Whole $A[r]$ | $D[r]=0$ | $c^k$ on $A^k[r]$ |
| $A[r]=[p]$ | $D[r]=0$ | $c^k$ on $A^{k-1}[p]$ |
| $A[r]=[p]+[q]$, $p\ne q$, $c=2$ | $D[r]=0$ and both derivatives contain $[r]$ | $2^{k-1}$ on each of $A^{k-1}[p]$ and $A^{k-1}[q]$ |

In the last row $D[p]+D[q]=2[r]$ forces $a=1$ on each side. To read the last two rows as formulas for individual irreducibles one needs irreducibility of the continued inductions. One sufficient assumption is that once the parameter already contains $P$, induction again gives one irreducible with the enlarged parameter. Also assume each constituent has the expected parameter and restricts to the old generator values. Then each continuation keeps the pairing of its first member. The two continuations remain distinct even without a separating sign. If $D[p]=D[q]$ and $A^j[p]=A^j[q]$ for $j>0$, applying $D$ and cancelling gives $jc A^{j-1}[p]=jc A^{j-1}[q]$. Descend to $p=q$, a contradiction.

The Library calculations [UnitaryDerivative](../../Langlands/Endoscopy/ECR/UnitaryDerivative.md) (`whole`, `constituent`, `split`, `after_split`) use ordinary powers. [UnitaryLine](../../Langlands/Endoscopy/ECR/UnitaryLine.md) adds reduction, removal with occurrence and restriction, and irreducibility on repetition. Its `highest` gives a positive divided coefficient bounded by $c^k$ and records vanishing at the next order. In particular the bound suffices to force $1$ for $c=1$. These are implications from the laws specified there.

The direction of the calculation matters when applying the table.

* **Start with one residual member.** Given the unitary line and pair restriction, [`splitUnitary`](../../Langlands/Endoscopy/ECR/SplitUnitaryProof.md) takes a specified reduced $r$, a split into two distinct members and both reciprocity bounds. It constructs the two distinct continuations at every $k\ge 1$. Each retains the generator values of its first summand. The ordinary powers have coefficients $k!2^{k-1}$ on each branch and $k!2^k$ on the whole induction.
* **Start with an arbitrary member of the enlarged packet.** Under the unitary line laws, [`UnitaryLine.highest_split`](../../Langlands/Endoscopy/ECR/UnitarySplit.md) removes pairs to find a residual $r$. Its `SplitStart` assumption concerns **every** member with that residual parameter, so it covers the member reached by removal. The analogous `highest_irreducible` uses `IrreducibleStart`. A calculation at just one $r$ would require a separate reason that it is the residual member in question.

## Rank-one test

Take a nontrivial smooth quadratic character $\chi$ of $F^\times$ in odd residue characteristic. It is unitary, supercuspidal on $\mathrm{GL}_1$ and self-dual. In the form of Appendix A, p. 140, ${}^t g J'_2g=\det(g)J'_2$, so $\mathrm{Sp}_2=\mathrm{SL}_2$. See the [binary symplectic isomorphism](../../Langlands/GroupScheme/SpecialLinearBinarySymplectic.md) `toSpecialLinear`. With the upper triangular Borel $B$ and $t_a=\operatorname{diag}(a,a^{-1})$, conjugation on the upper unipotent coordinate multiplies it by $a^2$. Normalized induction uses $\delta_B^{1/2}(t_a)=|a|$ and normalized Jacquet modules use the inverse factor.

The group of the zero symplectic space consists of the identity. Its unique irreducible is $r=\mathbf1$ by [`spZero_unique`](../../Langlands/Endoscopy/SL2Residual.md). The standard dimension $2n+1$, orthogonal sign and trivial determinant in §1.5, pp. 19–20, give the trivial one-dimensional parameter $\phi_0$ at $n=0$. Write $\chi$ also for the corresponding Weil character via local class field theory. At $n=1$ put $\phi=\chi\oplus\mathbf1\oplus\chi^{-1}$ with trivial $\mathrm{SL}_2$ factors. It is bounded, orthogonal and has determinant one. Thus $\phi$ is tempered. Deleting the two $\chi$ blocks leaves $\phi_0$ with no further pair.

### The representation calculation

By [`quadraticSplit`](../../Langlands/Endoscopy/SL2QuadraticSplitProof.md) the normalized principal series $I=\operatorname{Ind}_B^G(\chi)$ splits as two inequivalent irreducible summands $p,q$. The two normalized Bruhat terms of $\operatorname{Jac}_B(I)$ are $\chi$ and $\chi^{-1}$. They coincide, so the whole Jacquet class is $2[\chi]$. By normalized reciprocity each inclusion gives a nonzero map from the corresponding Jacquet module to $\chi$. Additivity forces each module to have length one. Thus $D_\chi[p]=D_\chi[q]=[r]$ and the next derivative vanishes by rank.

Here is how to check the two counts on actual coinvariants.

* **Whole induction.** Apply [`bruhatJacquet`](../../Langlands/Endoscopy/SL2BruhatJacquetProof.md) at $s=0$. It gives $\dim I_N=2$ and describes the torus action through evaluation at $1$ and its kernel. Write $T_a$ for the unnormalized action on $I_N$ and $\lambda_a=\chi(a)|a|$. Then $T_a-\lambda_a$ takes values in that kernel and kills it. Hence $(T_a-\lambda_a)^2=0$. This proves the generalized weight assertion in [`whole_multiplicity`](../../Langlands/Endoscopy/SL2DerivativeCount.md) without using a splitting.
* **Two nonzero complements.** A nonzero section of either summand has a right translate nonzero at $1$. Thus evaluation on $I_N$ is nonzero on the image of each summand's coinvariants. The projection to one summand is surjective on coinvariants and kills that nonzero image from the other. Since $\dim I_N=2$, each summand contributes a line. Evaluation determines its character. Their images span $I_N$, so each $T_a$ actually acts by the scalar $\lambda_a$. After twisting by the inverse of the inducing half modulus, the simultaneous ordinary $\chi$-eigenspaces exhaust all three modules. [`normalizedWeight_of_isCompl`](../../Langlands/Endoscopy/SL2NormalizedDerivative.md) proves this with dimensions $2,1,1$ from `BruhatJacquetStatement` and a nontrivial complementary splitting. It needs no prior Jacquet-line assertion about the summands.

* **Residual action.** [`pureJacquet_of_isCompl`](../../Langlands/Endoscopy/SL2Residual.md) includes the $\mathrm{Sp}_0$ factor of the Levi and identifies the full normalized actions with $\chi\boxtimes(r\oplus r)$ for $I$ and $\chi\boxtimes r$ for each summand. The irreducibility clauses of `quadraticSplit` ensure both complements are nonzero. For the corresponding generalized weights before normalization, apply [`whole_and_summands`](../../Langlands/Endoscopy/SL2DerivativeCount.md) to `bruhatJacquet F` and `quadraticSplit F`.

For instance take $F=\mathbb Q_3$ and the [unramified character](../../Langlands/AllField/Group/GL/UnramifiedCharacterSupplement.md) $\chi(a)=(-1)^{\operatorname{ord}_3(a)}$. It is trivial on the units of $\mathbb Z_3$, takes $3$ to $-1$ and has square one. The calculation therefore applies to this character.

### The packet step and the scope of the discrepancy

The following deduction uses the packet results in the literature. The Jacquet isomorphisms alone do not identify a tempered packet.

1. In the notation of §§1.5–6, pp. 20–21, the three generators for $\phi$ have labels $\chi,\mathbf1,\chi$. The subgroup $A_\phi^0$ identifies the two $\chi$ generators, and killing $z_\phi$ then kills the $\mathbf1$ generator. The quotient $\mathcal A_\phi$ has order two, while $\mathcal A_{\phi_0}$ is trivial. Thus there is no choice of residual sign.
2. Use the tempered packet induction rule stated in the first reduction of §5.2, p. 98 (TeX lines 7143–7165). For $\phi=\phi_1\oplus\phi_0\oplus{}^c\phi_1^\vee$, an irreducible $\pi$ belongs to $\Pi_\phi$ if and only if it embeds in $\tau\rtimes\pi_0$ for some $\pi_0\in\Pi_{\phi_0}$, where $\tau$ corresponds to $\phi_1$. The pairing restricts to that of $\pi_0$. Page 98 identifies the tempered hypothesis of §5 with Hypothesis C.0.1. Here $\phi_1=\chi$ and $\tau=\chi$.
3. With the usual rank-zero packet $\Pi_{\phi_0}=\{r\}$, the inclusions of $p$ and $q$ in $\chi\rtimes r$ therefore put both in $\Pi_\phi$ and give the required restriction. One can also deduce the rank-zero packet identification from the same induction rule and nonemptiness of $\Pi_\phi$. Take a member of $\Pi_\phi$, use the forward direction to get a residual member, and use uniqueness on $\mathrm{Sp}_0$. For Arthur's nonarchimedean tempered packets, Theorem 1.5.1(b), p. 42, supplies nonemptiness in rank one by the bijection with the characters of the component group. This last route invokes that classification result separately.

Under these packet inputs the failure is confined in this example to the **numerical self-dual coefficient** in the last sentence of Remark C.4.6 on p. 177. Here $k=1$, $D_\chi^{(1)}=D_\chi$, and $m=1$ for each member, while the printed $2^k=2$ is the count for $I$. The embedding and pairing restriction hold. The irreducible first step in the table explains why one cannot replace $2^k$ by $2^{k-1}$ uniformly.

## What the later arguments use

The TeX label `0-derivative` occurs at Remark C.4.6 and has one explicit cross-reference, in the proof of Lemma 7.2.2(2) on p. 123. The following distinctions also cover indirect uses.

### Lemma 7.2.2 and the initial case

Definition 7.2.1 and Lemma 7.2.2 on pp. 122–124 start with an almost supercuspidal member for a co-tempered parameter of good parity. Its Aubert dual is tempered and almost supercuspidal. Part (1) uses Corollary C.4.5 and pairing transport. For part (2), the following is sufficient **at the zero-derivative step**, with the positive-twist formulas, Aubert compatibility and reconstruction of standard data supplied separately.

For a length-one block $b$ on the relevant self-dual line, write $h$ for its multiplicity in the current tempered parameter and $k=\lfloor h/2\rfloor$. Require a member $r$ obtained by deleting $2k$ copies, with unchanged generator values wherever the generator survives, such that

$$
D^k[\sigma]=n[r]\quad(n>0),\qquad D^{k+1}[\sigma]=0.
$$

One can use $n=k!m$ from `UnitaryLine.selfDual`. No numerical value of $m$ beyond positivity is needed. When $h=1$ this includes the order-zero identity and reduction. For odd $h$ a copy survives. For positive even $h$ the length-one block disappears. This parity is a property of the **parameter multiplicity** $h$, independent of $n$.

Here are the uses in the reconstruction argument.

1. Removing the pairs and then applying the positive derivatives preserves a positive multiple of the residual member at each step. Composing on distinct lines multiplies those positive integers. This reduction uses the residual label, its parameter and signs, and positivity.
2. Transport through Aubert duality sends the residual class to its dual and transfers the next-order vanishing. In reconstructing the standard module one needs this vanishing to certify maximality. For each even class with largest length $2y_i+1$ and $y_i>0$, the segment is $[0,y_i]_{\rho'_i}$ and one deletes $S_1\oplus S_{2y_i+1}$ on that line from the tempered parameter of the starting dual to obtain the tempered tail. The pair restriction in the inducing step recovers the surviving signs. A class with $y_i=0$ gives no such segment.
3. The sign change for a positive even class supported only at length one requires a further argument. After reducing the other classes, use one-pair removal down to a residual discrete member $t$ with this class absent. Assume $A[t]=[p]+[q]$ with opposite new generator values and both reciprocity bounds. Also assume the isolated Aubert identity $[u]+[\widehat u]=AD[u]$ for each first summand $u$. The split calculation gives $D[u]=[t]$, so cancellation forces Aubert duality to exchange the summands. Compatibility with induction and restriction carries the sign through repetitions. Positivity alone would not give this exchange.

The [initial reconstruction](../../Langlands/Endoscopy/CoTempered/InitialRecovery.md) distinguishes two inputs in `InitialRecoveryRules`. The following applications of [the unitary line](../../Langlands/Endoscopy/CoTempered/InitialUnitary.md) explain which numerical information they use.

* For `zero`, apply `InitialZero.of_unitaryLine` at each length-one class. The ordinary coefficient $k!m$ is positive. The class label, remaining signs and next-order vanishing pass to the reconstruction. The value of $m$ is immaterial.
* For `split`, apply `InitialRankOne.of_unitaryLine` on the isolated classes. This uses pair removal, the isolated splitting with the two reciprocity bounds and opposite new signs, and the alternating Aubert identity. Given pair restriction and square-one generator values, the same isolated splitting also gives both continued signs and the precise branch counts via `InitialIsolatedSplit.branches` and `splitUnitary`. Those counts are unnecessary for the `zero` input.

The reconstruction still needs the positive-twist rules, Aubert transport, restriction under induction and `InitialStandardStep`. Compare Atobe–Mínguez, Proposition 5.4, pp. 397–398. The proof keeps the result of the derivative string up to multiplicity on p. 398 and treats the last isolated class by a length-two induction and Aubert exchange. This is a model for the argument in AGIKMS. Its use for a given group requires the corresponding representation-theoretic inputs there.

Part (3) of Lemma 7.2.2, pp. 123–124, first uses the positive-twist theorems and Lemma 7.1.3. It applies the proof of (2) again at $\phi'=\phi_0\oplus 2(\rho_{\mathrm{GL}}\boxtimes S_1)$. The parity used on p. 124 is again that of the parameter multiplicity. In §7.3 the left side of the scalar equation uses (2) on p. 126 and the pairing comparison uses (3) on p. 129.

### Other derivatives and multiplicities

* Lemma 7.2.3, pp. 124–126, starts the inductive case with $x>0$ and $2x$ integral. Sections 7.4–6, pp. 129–137, use Corollary C.5.2 on pp. 129, 131 and 133. These steps use strictly negative twists on the Aubert side. A segment can include zero without the highest derivative under consideration being untwisted.
* In particular, Lemma 7.6.1, pp. 133–135, uses multiplicity-free induction and disjointness of induced summands. It cites the packet induction propositions on p. 134. Multiplicity in the induced packet and the coefficient of a fixed cuspidal line in the Jacquet module are different quantities.
* In Appendix C, Lemma C.2.2, p. 168, assumes failure of conjugate self-duality. Lemma C.2.3, pp. 168–169, transports derivatives under Aubert duality. The diagram in §C.3 starts with real $x$ on p. 169, but the calculation leading to Lemma C.3.1 on p. 170 takes $2x$ a positive integer. Section C.4 fixes $x>0$ on p. 171 for the highest-derivative computation, including Theorems C.4.3–4 on pp. 174–176.
* Corollary C.4.5, p. 176, characterizes reduction at **nonzero** twists. Its final cuspidality argument uses nonvanishing at zero, an embedding, temperedness of the residual representation and the occurrence of a pair in the parameter. A discrete parameter excludes the pair. No count of the copies in the derivative is needed.
* Proposition C.5.1 and Corollary C.5.2, pp. 177–178, start with a twist $-x$ for $x>0$ and continue with $-(x+1),\ldots,-y$. They do not require a coefficient at zero.

Thus the initial argument can retain the highest order, residual member, restriction of generator values and an unspecified positive scalar, together with the independent isolated splitting and exchange inputs above. This observation concerns the use of Remark C.4.6. It does not establish the remaining hypotheses of the reconstruction or the local intertwining relation.

## Source versions

Page numbers are printed pages. The following identifiers and SHA-256 hashes specify the sources.

* Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`, `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The cross-reference check uses `agikms-2410-13504-v3`, `2410.13504.tex`, `079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`, lines 9083 and 13046–13072.
* Arthur, *The Endoscopic Classification of Representations*, `arthur-2013-endoscopic-classification`, `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, `mok-1206-0882-v5`, `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, `atobe-minguez-explicit-zelevinsky-aubert-2023`, `Atobe-Minguez--The explicit Zelevinsky-Aubert duality--2023.pdf`, `fb3a6000cebd62e961b83a2db76cff779d171b945c6ec779a576cbadbf1b59b7`.
