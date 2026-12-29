# Realization of the central defect

Write $K=\overline F$ for the algebraic closure of a number field, $B=K\otimes_F\mathbb A_F$, $\Gamma=\operatorname{Gal}(K/F)$, and $\Delta:G(K)\to G(B)$ for extension of scalars. For a cochain $a$ write

$$d a(\sigma,\tau)=a_\sigma\,\sigma(a_\tau)\,a_{\sigma\tau}^{-1}.$$

`CentralDefectRealizationStatement` asks that, for every simply connected semisimple $G$ over $F$ and $z:\Gamma^2\to G(K)$ with values in the scheme centre, if a locally constant $m:\Gamma\to G(B)$ satisfies $dm=\Delta z$, then some locally constant $n:\Gamma\to G(K)$ satisfies $dn=z$. No separate normalization or continuity of $z$ is assumed.

This module proves the equivalence of that assertion with `SimplyConnectedDefectStatement`, the change of base point in the reduction of Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem IV.2.2, pp. 513–515. The equivalence isolates the degree-two question after using the degree-one theorem `Adelic.crossedRealization`. It does not establish the degree-two assertion.

## From matching defects to a change of base point

Given $m$ as in `SimplyConnectedDefectStatement`, choose a geometric preimage of each defect. Commutation with geometric points follows by injectivity of $\Delta$ and scheme centrality over $B$. For a connected reductive group this implies scheme centrality over $K$ by `InnerFormCochain.isCentralPoint_of_commute`.

Assume the realization statement and take $n$ realizing the resulting $z$. Put $N=\Delta n$ and $w_\sigma=m_\sigma N_\sigma^{-1}$. In `Adelic.diagonal_of_matching_defect` the equality of defects and their centrality give

$$w_{\sigma\tau}=w_\sigma N_\sigma\,\sigma(w_\tau)N_\sigma^{-1}.$$

Indeed, the right side is $m_\sigma\sigma(m_\tau)(N_\sigma\sigma(N_\tau))^{-1}$, which is the conjugate of $w_{\sigma\tau}$ by the common defect. By `Adelic.exists_twisted_action`, the image of $w$ in the corresponding inner form is a locally constant crossed cocycle. Use `Adelic.crossedRealization` in this form and pull the resulting point back to $v\in G(B)$. The corrected values $v m_\sigma\sigma(v)^{-1}N_\sigma^{-1}$ are diagonal. Multiplying by $N_\sigma$ proves the required assertion.

## Converse

The centrality of $z$ persists after extension of scalars. Apply the change of base point and take geometric preimages $n_\sigma$ of $v m_\sigma\sigma(v)^{-1}$. They are locally constant by injectivity of $\Delta$ and local constancy of the orbit of $v$, using the open fixing subgroup from `AdelicCoefficient.exists_open_fix`. The new defect is $v\Delta z v^{-1}=\Delta z$, so injectivity gives $dn=z$.

`langlandsCriterion_of_realization` combines the first direction with `langlandsCriterion_of_defect`. Its hypotheses are `InnerImageCoversStatement` and `CentralDefectRealizationStatement`.
