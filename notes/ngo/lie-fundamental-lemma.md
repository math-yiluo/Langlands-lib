# The Lie algebra fundamental lemmas and the Hitchin fibration

This map follows Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS **111** (2010), 1–169. All page numbers for Ngô 2010 refer to this edition. The [conventions](conventions.md) specify the measure, character and degree normalizations. The implications below describe the mathematics to formalize. The four names at the end are proposed interfaces, with no assertion of Lean proof.

## Inputs to the two local identities

* **Invariant theory.** §§1.1–4 and 2 connect the actual group to the quotient of its Cartan, the Kostant section and the smooth commutative regular centralizer $J$. One needs the integral extension of the centralizer maps as well as their description on the regular semisimple open. The full root product, its reduced divisor on the quotient and the complementary half product in 1.10.1–3 play different roles. In particular the square of the half product recovers the complementary product up to sign.
* **Endoscopy.** §§1.5–9 attach rational conjugacy classes in a stable class to cohomology and pair their invariants with characters. The pointed datum produces $H$, a finite map $\nu$ of Chevalley bases and the comparison of generic tori in 1.9.2. For 1.11.1 (pp. 21–22) take $a_H$ integral with $a=\nu(a_H)$ generically regular semisimple for $G$. For 1.12.7 (pp. 23–25) replace endoscopic inclusion by the common rational root identification, simultaneous pinned twist and good reduction of the pair. These yield two different comparisons of measures.
* **Local geometry.** §3 requires the affine Grassmannian, framed torsors and modifications, the affine Springer fiber $M_v(a)$ and the local Picard action $P_v(J_a)$. Approximation in §3.5 must preserve the action over residue field extensions. The dimension formula 3.7.5 uses the discriminant and conductor. Components, regular orbits and density are needed in addition to dimension.
* **Global geometry.** §4 passes to families of Higgs pairs and the Picard stack of centralizer torsors on a curve. For $a\in A^{\rm ani}(\bar k)$ let $U$ be the regular semisimple open of the geometric curve. Proposition 4.15.1 (p. 85) makes the quotient of $(\prod_{v\notin U} M_v^{\rm red}(a))\times P_a$ by the diagonal action of $\prod_{v\notin U} P_v^{\rm red}(J_a)$ a proper Deligne–Mumford stack. The gluing morphism to $M_a$ is a homeomorphism. An equivalence of stacks would be stronger. The counting argument also needs descent, the stabilizers and the action in this construction.

## Control of supports

1. Use §5 to stratify the pointed base by cameral monodromy and control the affine dimension $\delta$ of the neutral Picard. Root valuations in §5.7 supply local codimension bounds. The comparison with global sections has a range depending on the degree of the twisting bundle. Keep the resulting good open for each endoscopic group.
2. On the anisotropic locus establish properness, the finite component action and the character decomposition (§§6.1–3). Determine the top **ordinary** cohomology in §6.5 separately. The assertions of §6.4 are conclusions of chapter 8.
3. In 7.1–2 the weak abelian fibration has equal relative dimensions $d$, affine stabilizers and a polarizable Tate module of the neutral component, with radical the Tate module of the affine part. Theorem 7.2.1 (p. 113) assumes a geometrically irreducible finite type base over $k$, projectivity and pure relative dimension, self-duality of the constant sheaf in the sense of the paper, and $\delta$-regularity. For a geometric simple perverse constituent with support $Z$ one gets a geometric open $U$ meeting $Z$ and a nonzero local system on $U\cap Z$ whose pushforward to $U$ splits off $R^{2d}f_*\overline{\mathbf Q}_\ell|_U$. This identifies a support and need not recover the original local system. The character version requires control of the same character under the amplitude argument. Duality alone exchanges a character with its inverse.
4. Apply the inequality and equality cases to Hitchin, including the passage to the required stack setting. In 7.8.5 (p. 134) the support $Z$ of a geometric simple constituent of the $\kappa$-part is contained in a pointed endoscopic image. If it meets $\widetilde\nu(\widetilde A_H^{\rm good})$, it equals $\widetilde\nu(\widetilde A_H^{\rm ani})$. Use this extra hypothesis in continuation. The stronger conjecture 7.8.1 is unnecessary.

## Order of the comparisons

| Source | Input and output |
| --- | --- |
| §§8.1–4 | Count Frobenius twisted quotient groupoids. Identify the local mass by 8.2.5, compare characters and components, and use 8.4.4 to express the global trace as a product with its neutral Picard factor. |
| §8.5 | Compute the transverse local factors, including rational nonvanishing in 8.5.7. Use purity, trace comparison over extensions and the support result to continue over the good open. |
| §8.6 | Account for split central quotients and Levi descent. Approximate the designated local parameter by a global section with transverse auxiliary places over sufficiently large finite extensions. Cancel the auxiliary factors, transfer by approximation and descend the eventual trace equality using 8.1.14. This gives 1.11.1. |
| §8.7 | Now apply 1.11.1 at every place. Compare all traces, separate degrees and obtain arithmetic 6.4.2 after semisimplification. Geometric semisimplicity and descent of each geometric datum to a finite extension yield 6.4.1 (pp. 109–110). |
| §§8.8.1–6 | Identify the paired bases and compare neutral Picards. Compare stable traces on the smooth open and extend to the good open by stable support. |
| §§8.8.7–8 | Globalize to obtain local 1.12.7, then reverse the argument for all places to obtain 8.8.2. The latter compares semisimplified graded stable perverse sheaves over the common anisotropic base when the centres contain no split torus over the geometric curve. |

Two points matter in implementing §8.6. The opening paragraph on p. 161 says “elliptique”, whereas the hypotheses on p. 21 impose no such restriction. A proof with that restriction still needs the reductions in 8.6.1 for general data. Also the displays on p. 163 leading to the last orbital identity interchange the two fiber labels relative to pp. 158 and 164. Use the [mass calculation](conventions.md#mass-and-trace) to fix the direction before cancellation.

## Interfaces with the weighted comparison

The proposed namespace is `Langlands.Ngo`. Each local statement quantifies over the actual unramified data and all compatible choices of centralizer measure described in the [conventions](conventions.md).

* `OrdinaryStatement` gives $O_a^\kappa=q_v^{r_v}SO_{a_H}$ for the two integral Lie algebra unit functions.
* `NonstandardStatement` gives $SO_{a_1}=SO_{a_2}$ for corresponding integral generically regular semisimple parameters of a good pair.
* `EllipticComparisonStatement` specializes 6.4.1–2 to [Halleck-Dubé](https://arxiv.org/abs/2611.26750v1), 14.10. On the pointed elliptic open with anisotropic centre, for each torsion $s$ and degree $i$, the geometric fine $s$-part is a sum over geometric elliptic $(s,\rho_s)$ of pushed stable parts in degree $i-2r_s$ with twist $(-r_s)$. For an arithmetic extension of a datum the pulled back comparison is over the finite field after semisimplification.
* `PairedEllipticComparisonStatement` needs the twisted base identification, isogenies on the connected centralizers and neutral Picards, and for every $i$ an arithmetic semisimplified comparison of fine trivial parts on the common elliptic open. See 17.10–11 and the use of 8.8.2 in §17. A common-characteristic specialization leaves any broader characteristic range to be justified separately.

The [weighted comparison](../endoscopy/weighted-fundamental-lemma.md) further needs truncation, continuation away from the elliptic open, weights and volume and lattice factors. The local identities above do not include transfer to mixed characteristic, the group or twisted versions, or those weighted extensions.

## Companion sources

* Ngô, [*Fibration de Hitchin et endoscopie*](https://arxiv.org/abs/math/0406599v4), motivates the geometric interpretation of elliptic endoscopy. Compare the separate global purity problem there.
* Laumon–Ngô, [*Le lemme fondamental pour les groupes unitaires*](https://doi.org/10.4007/annals.2008.168.477), Appendix A.3, especially A.3.1, is the fixed point reference for 8.1.6. Check Frobenius and the direction of the cocycle when using it.
* Ngô, *Decomposition theorem and abelian fibration*, in *On the Stabilization of the Trace Formula* I (2011), §3, Theorem 2, p. 258, gives a second formulation of the support argument.
* Bouthier–Česnavičius, [*Torsors on loop groups and the Hitchin fibration*](https://arxiv.org/abs/1908.07480v4), §§3.1–2 and 4.3, treats loop torsors and a product formula beyond the anisotropic locus. Compare the hypotheses and the gluing map before using it for 4.15.1.
* Chaudouard–Laumon, *Le lemme fondamental pondéré* [I](https://doi.org/10.1112/S0010437X10004756) and [II](https://doi.org/10.4007/annals.2012.176.3.6), introduce the truncated geometry and extend the cohomological comparison. The elliptic restriction is the place to compare their base, supports and degree convention with Ngô's.
