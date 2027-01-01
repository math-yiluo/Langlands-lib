# Proper traces from the lower packet decomposition

`SiteInductionStatement` gives `LevelResolution.Induced` at one Hecke level from the lower decomposition of each selected proper operator. This is the trace calculation of Arthur, *The endoscopic classification of representations* (2013), §4.2, pp. 180–182, ending in Corollary 4.2.4, (4.2.11), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.4, pp. 115–116, (5.4.3)–(5.4.9), with an extra resolution by joint spectral labels. The horizontal summation is performed separately for each lift of a parameter.

Fix a level, a test, and a set $T$ of joint labels. Let $p$ range over `LevelSums.Regular`, so it records a lift, a Levi parameter in its orbit and a regular Weyl element $w_p$. `SiteInduction.Lower` gives the proper regular class $j(p)$ and identifies its Weyl order and absolute determinant. It also gives a `LeviProjection.Packet` for each $p$, with the prescribed scalar $r_0(w_p)$, signs $\varepsilon(w_p,m)$ and normalized character values $a(w_p,m)$. This supplies the lower multiplicity per lift, extension identities, normalization on occurrences and the joint series of normalized traces.

`Lower.Realizes` concerns the actual operator `piDisc` on the selected induced space for each proper class $j$ and each $b\in T$. Its `LeviTrace.Decomposition` must have retained indices

$$
(p,i,h),\qquad j(p)=j,\quad i\in I_p,\quad 0\le h<n_{pi}.
$$

Here $I_p$ indexes the lower packet and $n_{pi}$ is its multiplicity at this lift. The integrated compression on each copy must equal that member's raw trace at $b$. The hypothesis includes the orthogonality condition for all omitted summands and the absolute trace bound of `LeviTrace`. These decomposition and packet hypotheses have to come from the inducing data, including the lower classification. They do not assume a multiplicity formula on the ambient group.

Given `LeviTraceStatement` and `LeviProjectionStatement`, the resulting expansion is

$$
 H.\mathrm{proper}(J,f,j,b)=
 \sum_{p:j(p)=j}|M|^{-1}\sum_{m\in M} r_0(w_p)\varepsilon(w_p,m)A_{pmb},
 \qquad \sum'_{b\in T} A_{pmb}=a(w_p,m).
$$

The horizontal fibre is indexed by $M$. The Weyl order and determinant are identified here for the later trace formula weights. They do not multiply the individual trace in this equality.
