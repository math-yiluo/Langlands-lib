# Spectral signs in opposite root spaces

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 218 and 221–224, reduces Lemma 4.3.1 to matching two signs in
(4.6.7) and (4.6.12)–(4.6.13). Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv v5, §5.8,
pp. 144 and 147–148, uses the same comparison for Lemma 5.5.1 in
(5.8.17) and (5.8.26)–(5.8.29).

`SpectralSignStatement` first treats a matrix $T$ on a pair of dual
spaces, with form $J=\left(\begin{smallmatrix}0&I\\ I&0\end{smallmatrix}\right)$.
Suppose $T^tJT=J$. For each index $j$ the positive vector maps into the
positive summand if $j\notin S$, and the negative vector does so if
$j\in S$. Then $\det T=(-1)^{|S|}$. Neither summand needs to be preserved.

For the ordinary spectral comparison, take a normalizer representative
$s$ and write $w$ for its action on the character lattice. The data use
two sets of positive roots. $\Phi$ gives the relative roots in the
ambient Lie algebra and $\Psi$ gives the roots of the connected
parameter centralizer. Write $I_w(\Phi)$ for the positive roots whose
images are negative. `rootSign Ψ w` is $s^0_\psi(w)=(-1)^{|I_w(\Psi)|}$.

A `Family` supplies a `Splitting` for each multiplicity space selected by
`R.minus` in the adjoint decomposition. In these coordinates
$\lambda_k(s)$ acts by a Levi matrix on weight zero and a matrix as above
on the pairs of opposite weights. Each positive coordinate has a weight
in $\Phi$. The exchanged set $S$ consists of those with weight in
$I_w(\Phi)$. Let $m_\alpha$ count all positive coordinates of weight
$\alpha$ across the selected factors, with multiplicity. The product of
the Levi determinants is `leviSign D`, the extension $\varepsilon'_\psi(u)$
in these coordinates.

Given `AdjointSignStatement` and the expansion
$$
r=\left(\prod_{\alpha\in I_w(\Phi)}(-1)^{m_\alpha}\right)s^0_\psi(w),
$$
the assertion is
$$
r\,\varepsilon'_\psi(u)=\varepsilon_\psi(x_s)s^0_\psi(w).
$$
Here $x_s$ is the component of $s$. The assertion works for any supplied
matrices and root sets satisfying the displayed conditions. Constructing
the weight coordinates, identifying the Levi determinant with the sign
in the spectral expansion and evaluating the analytic normalizing factor
are separate inputs. The determinant comparison uses dual bases in place
of the decomposition into cyclic representations on pp. 222–224.
