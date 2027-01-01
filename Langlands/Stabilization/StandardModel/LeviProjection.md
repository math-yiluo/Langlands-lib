# Multiplicity projection on a Levi normalizer fibre

`LeviProjectionStatement` isolates the character calculation underlying Arthur, *The endoscopic classification of representations* (2013), pp. 181–182, Corollary 4.2.4, (4.2.11), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, pp. 115–116, (5.4.3)–(5.4.9). The resolution by a further label $b\in T$ lets one use the calculation before collecting the joint Hecke labels of a proper class.

A `LeviProjection.Packet` refers to one lift of a fixed lower parameter at one Weyl element and test. Arthur's parameter multiplicity counts separate lifts in this convention. The finite group $C$ models the lower component group. The argument needs only a group and one-dimensional characters. The bijection $e:C\to M$ chooses an origin in the horizontal fibre $M$. Each packet index $j$ has a character $\chi_j$, and $s$ denotes the sign character. The lower multiplicity hypothesis assigns $n_j=1$ exactly when $s\chi_j=1$ and zero otherwise. The functions $\varepsilon,\rho_j$ on $M$ extend $s,\chi_j$ in the sense that

$$
\varepsilon(e x)=s(x)\varepsilon(e1),\qquad
\rho_j(e x)=\chi_j(x)\rho_j(e1).
$$

For $n_j\ne 0$ require $\varepsilon(e1)\rho_j(e1)=1$ and the identity $U_{jb}=r_0 R_{jb}$ between raw and normalized traces. Finally assume that for each $m$ the series $\rho_j(m)R_{jb}$ on $T\times I$ has sum $a(m)$. These are the lower multiplicity, extension, normalization and character inputs. In particular the series hypothesis includes convergence on the entire packet.

The conclusion gives the horizontal formula $n_j=|M|^{-1}\sum_m\varepsilon(m)\rho_j(m)$ and two convergent sums. With $A_{mb}=\sum'_j\rho_j(m)R_{jb}$ defined by `Packet.term`, they are

$$
\sum'_b A_{mb}=a(m),\qquad
\sum'_j n_j U_{jb}=|M|^{-1}\sum_m r_0\varepsilon(m) A_{mb}.
$$

Thus each individual label can be compared with the horizontal average before the sum over labels. The decomposition of a proper trace into the raw packet traces is a separate input.
