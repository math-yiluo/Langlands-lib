# Source map for local intertwining and the Arthur–Mok classification

The arrows below describe mathematical dependencies. Each row identifies an obligation, including the hypotheses that persist at that point. The [interface design](classification-interfaces.md) gives the conventions and the separate local and global dependency chains. A source reference gives no Lean proof.

## Editions and locators

The following keys refer to the indicated PDF files by literature ID and SHA-256. Page numbers in the local intertwining paper are printed page numbers. Its TeX companion in `agikms-2410-13504-v3` helps distinguish bars, superscripts and component indices in displays.

| Key | Edition and principal locators | PDF SHA-256 |
|---|---|---|
| AGIKMS | Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`, §§0–7 and Appendices A–F | `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23` |
| Arthur | *The Endoscopic Classification of Representations*, `arthur-2013-endoscopic-classification`, Thms 1.5.1–2, Prop. 2.1.1, §§2.2, 2.5, Chs 6–8 | `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d` |
| Mok | *Endoscopic classification of representations of quasi-split unitary groups*, `mok-1206-0882-v5`, Thms 2.5.1–2, §§3.5, 8.2, 8.4 | `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df` |
| MW I | Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1`, I.1.1, I.4.11, II.4.4 | `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d` |
| MW II | Same work, `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.1.1, VII.9.2, X.5.1 | `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83` |
| HD | Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, `halleck-dube-2611-26750-v1`, §§16.6, 17.9 | `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed` |
| KM | Kaletha–Mezo, *Refined local Langlands for discrete L-parameters of disconnected real reductive groups*, `kaletha-mezo-2605-06922-v1-pdf`, §5.2 and (6.1.1) | `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e` |

## Local results and the exact scope of induction

* **§§0.1–0.2 and 1.1–1.7, pp. 3–27.** Translate the roles of the three local inputs to Arthur and Mok. Fix the groups, measures and splittings first. Construct the extension on the standard module, then on its quotient (§1.4). Define the component pairing, the two matching character identities and the normalized integral operators before using them as hypotheses. Appendix A.6 returns to Proposition 1.7.2.
* **Theorem 1.8.1, p. 27.** Start with an irreducible generic tempered Levi representation. For $w\in W(M^\circ)$ stabilizing its isomorphism class, the new functional after normalized intertwining is the initial functional except in the full even orthogonal determinant-minus-one branch. There it is the functional for the conjugate datum composed with $L(\epsilon)$. The twisted GL branch has $w\in W(M,\theta(M))$ with $w\pi\simeq\pi\circ\theta$. Use §§2.1–2.3 for local coefficients and maximal reduction, §§2.4–2.5 for GL and classical groups, §§2.6–2.7 for the corrected normalization and rank-one checks, and A.1–A.5 for factor comparisons, splittings and character changes.
* **Theorem 1.9.1, p. 28.** For standard $P=MN$ of GL and a Levi A-parameter use $w\in W(\theta(M),M)$ with $w(\pi_\psi\circ\theta)\simeq\pi_\psi$. Compare the normalized operator with $\theta_A$ itself. The direction of the Weyl map has reversed. §§3.1–3.2 give GL and tempered input, §3.3 the quotient map, §3.4 the commutative diagram, and §3.5 the untwisted comparison. Equality of distributions alone would lose the quotient diagram.
* **Lemma 1.10.2, pp. 31–32.** Retain the packet with (ECR1) and (ECR2), multiplicity-free induction from each Levi member and disjoint sets of constituents for inequivalent Levi members. Repeated occurrences in the Levi packet are allowed. Match the sizes of the two fibres over an irreducible constituent and its inducing class. Compare character coefficients to pass between (A-LIR) and the individual summand relations. A repeated occurrence must contribute again to the sum.
* **Theorem 5.4.1, pp. 102–103.** Hypothesis 5.1.1 requires tempered packets satisfying both character identities for all standard dimensions at most the given one. The packet consists of Aubert duals, with the original pairing multiplied by $(-1)^{r(\phi)-r(\phi^+)-r(\phi^-)}$. Prove descent of the pairing and both character identities. Proposition 5.1.2 and §§5.2–5.3 supply the sign through reductions to supercuspidals. Keep this route independent of Hypothesis 4.4.2.
* **Theorem 1.10.5, pp. 32–33.** Work over a nonarchimedean local field of characteristic zero. Under Hypothesis 1.10.4 construct the multiplicity-free co-tempered packet and pairing satisfying (ECR1) and (ECR2). For the summand relation take the parabolic with Levi $\mathrm{GL}_{k_t}(E)\times\cdots\times\mathrm{GL}_{k_1}(E)\times G_0$ and co-tempered parameter with each GL summand irreducible and conjugate-self-dual. Quantify over each Levi packet member and each irreducible summand of its induction. Corollary 1.10.7 gives the distributional equality for every co-tempered parameter and every $u\in N_\psi$. Remark 1.10.6 postpones unitarity to Arthur Prop. 7.4.3 and Mok Prop. 8.4.2.

### Supporting arguments

| AGIKMS | Input and output to keep separate |
|---|---|
| §§4.1–4.5, pp. 79–97 and B.1–B.5, pp. 156–164 | Construct the complex, differentials and involution. Transport the intertwiner and orientations under twisting before passing to the Grothendieck group. Check the example in §4.2 and Lemma 4.1.4. Compare endoscopic characters and compute $\beta$ in the appropriate hypothesis range. |
| C.1–C.5, pp. 164–179 | Pass from Tadić’s formula to derivatives, twisted Jacquet compatibility, highest derivatives and Langlands data. Track Hypothesis C.0.1 and Theorems C.4.3–4 with Corollary C.4.5. |
| §§6.1–6.5, pp. 103–119 | Use Hypothesis 6.1.1 and Remark 6.1.2, including the proper-Levi inputs of §§4 and B. Reduce to one GL block, halve the problem in Lemma 6.3.2, separate highly non-tempered summands and compare the two composites of the diagram. |
| §§7.1–7.6, pp. 119–137 | Retain good parity and same-type conditions where used, the initial calculation and all three inductive cases. Case (c) needs the distinction between scalar and distributional relations, in particular in applying Lemmas 7.6.1–2. Compare meromorphic expressions before evaluating at zero. |
| D.1–D.5, pp. 179–195 | D.1.2 assumes packet size greater than one, (ECR2) and D.1.1 for proper endoscopic factorizations. Treat the singleton case separately. D.2.1 removes a scalar from an assumed proportionality, using the generic packet properties and action by one on the generic constituent. Retain the Weil index and epsilon calculation in D.5. |
| E.1–E.5, pp. 195–202 | Establish the real disconnected discrete comparison and the tempered twisted identity by different arguments. See the [real comparison](classification-interfaces.md#real-comparison). |
| F.1–F.8, pp. 202–222 | Translate factors, reciprocity, GL correspondence, Langlands and Tate–Nakayama pairings, unramified parameters, endoscopy and the classification statements together. Keep track of which duals enter on each side. |

## Global prerequisites

AGIKMS §0.3 points to MW I.4.11 for Arthur Prop. 2.1.1 and a use in Cor. 8.4.5. A simultaneous transfer theorem has a compatibility condition across endoscopic data, including nonelliptic data. Separate the existence of one transfer from the characterization of the whole image.

AGIKMS §0.4 records a conditional step at MW II.4.4. Both the standard and nonstandard weighted Lie algebra inputs occur in the passage to twisted groups. The former also enters ordinary stabilization. HD §§16.6 and 17.9 are later equal-characteristic sources. A characteristic-zero application needs comparison of fields, measures, labels, coefficients and bounds, the passage to general stable geometric distributions, and a separate treatment of excluded places. Track the nonstandard input also at MW VII.9.2. Neither the unweighted fundamental lemma nor a split calculation settles these obligations.

The output of stabilization must be related to the actual discrete spectrum. MW X.5.1 distinguishes discrete terms in the formula from the discrete automorphic part. The endpoints are Arthur Thms 1.5.1–2 and Mok Thms 2.5.1–2 with their specified equivalence and multiplicity conventions. The locator for Mok is the arXiv edition above. Correspondence with a later edition or correction needs an explicit comparison of hypotheses and normalizations.
