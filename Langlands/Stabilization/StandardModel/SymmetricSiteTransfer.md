# Transfer for symmetric source tests at an ordinary site

`Langlands.Stabilization.StandardModel.SymmetricSiteTransferStatement` organizes the ordinary terms of Arthur, *The Endoscopic Classification of Representations*, §4.4, pp. 191–196, especially (4.4.1)–(4.4.3). For the unitary version see Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 122–127, especially (5.6.2)–(5.6.7). The result constructs `LevelResolution.Transferred` for the proper Hecke system of an ordinary site, adjoining the principal prediction.

The data `SiteTransfer.Lower` and the conclusion are those of
[`SiteTransferStatement`](SiteTransfer.md). That formulation assumes matching
symmetric targets for all source tests. Here only symmetric source tests
require matches.

## Parameters over one label

Fix a realization `R` of the embedded classes with `R.Factors`, a finite set of ambient lifts $A$ identified with outer cosets $O/H$, and constants $\tau$ satisfying the support and central quotient conditions. A pair records an ambient lift, a full elliptic class and an outer coset at that class. `SiteTransfer.Lower` assigns a proper datum $d$ to each nonprincipal pair and `none` exactly to the principal pairs. The correspondence between parameters and pairs is an input. For each $d$ there is a finite list $I_d$ of lower parameters in bijection with the pairs assigned to $d$. Each $i\in I_d$ has a Hecke class $b_i$ and a stable character $F_i$ on the symmetric tests. These labels refer to the lower group, so several distinct labels may project to the same ambient label $c$.

## Inductive input

`Lower.Multiplicity` requires all $b_i$ to project to $c$ and requires, on every class $b$ projecting to $c$,

$$C_d(g)(b)=\sum_{i\in I_d,\ b_i=b}|\mathcal S_{\phi_i}|^{-1}\tau(B_{\phi_i}^\circ)\varepsilon_{\phi_i}(s_{\phi_i})F_i(g).$$

Here $C_d$ is the supplied class expansion, $\phi_i$ is the actual lift at the corresponding embedded datum, $B_{\phi_i}$ is its barred centralizer, and the sign uses the adjoint root numbers of that lift. This is the classwise form of the **lower** stable multiplicity input. Arthur applies Corollary 4.1.3 to the product of smaller groups on p. 191. Mok uses the smaller simple factors on pp. 122–123. The statement takes the resulting proper product formula as a hypothesis. It makes no stable multiplicity assumption on the principal datum.

`Lower.Characters` requires transfer of the individual stable characters to the translated ambient endoscopic forms for matching symmetric tests. The theorem also assumes a matching symmetric target test exists for each **symmetric source test**, as in `SimpleSites.Products`, and that on every lower occurrence the chosen ordinary representative satisfies `SiteWeight.Cyclic` and matches the embedded datum in the sense of `SiteWeight.Matched`. This last comparison concerns the coefficient only.

With the principal prediction and weight statements and their stated prerequisites, every symmetric source test has matching tests and a transferred expansion with `SitePrediction.form` in the principal slot. This is an intermediate step before summation over active data. The ambient stable distribution remains to be compared with that prediction.
