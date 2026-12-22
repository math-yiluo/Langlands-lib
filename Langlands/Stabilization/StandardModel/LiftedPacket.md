# Lifted packet expansions before the local intertwining relation

`LiftedPacketStatement` isolates the local computation in Arthur, *The endoscopic classification of representations*, §5.4, pp. 291–292, (5.4.8)–(5.4.9) and the ensuing expansion in the basis of (3.5.3). See also §6.1, p. 305, (6.1.5) for the ambiguity of the base point. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §6.4, pp. 183–184, uses the same computation between (6.4.17) and (6.4.18).

## Local data and hypotheses

Fix a local group, Haar measure and test submodule. A `LiftedPacket` gives a set of basis indices with `LiftedTrace` representatives. The intended indices are orbits of triples. For each Levi index $\pi$ and $r$ in the local R-group, `triple` selects the orbit and `project` transports the representing extension to the R-group. Its kernel is the specified central subgroup of the extension. Its value on the chosen lift must be conjugate to $r$. This is the part of the identification of the representation theoretic and endoscopic R-groups needed here. The conclusion detects $r=1$ precisely by membership of the lift in that subgroup.

The quotient $u:S\to R$ is surjective, with $R$ of exponent dividing two. Write $b_\pi$ for `pair`, $d_\pi(r)$ for the scalar `phase` used to express the normalized operator on the chosen representative, and $\Theta_{\pi,r}$ for its lifted trace before applying this scalar. The operator form uses the defining sum over $\pi$ of the twisted traces weighted by $b_\pi(s)$. The endoscopic form uses the constituent traces weighted by the endoscopic labels $\lambda_{\pi,j}(s)$. Both formulas use traces of integrated `TestAction`s. In applications these formulas must be identified with the local distributions.

The explicit input `Spectrum` is the decomposition of the normalized twisted trace on each induced block into the constituent characters weighted by their R-eigencharacters $\eta_{\pi,j}(r)$. `RelativeLabels` says that a base constituent on each block has label restricting to $b_\pi$ on $\ker u$ and that every label is the base label times $\eta_{\pi,j}\circ u$. This uses the relative compatibility of the two labelings. It is stronger than knowing only the set of restrictions. These local inputs correspond to R-group theory and the generic archimedean classification invoked by Arthur on pp. 291–292 and 305. This algebraic result leaves those inputs explicit. It neither proves the classification nor assumes the full intertwining relation at the parameter in question.

## Result

Assuming `OperatorTraceLinearityStatement`, the operator and endoscopic forms expand in the same $\Theta_{\pi,u(s)}$ with respective coefficients

$$
 a(\pi,s)=b_\pi(s)d_\pi(u(s)),\qquad
 a'(\pi,s)=\varepsilon_\pi(u(s))a(\pi,s).
$$

The conclusion supplies the sign characters $\varepsilon_\pi$. Their triviality is unnecessary. The result concerns finite expansions. Linear independence and interpolation of the basis traces are separate issues.
