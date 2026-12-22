# Intermediate parabolics in the geometric diagonal

This is a pointwise application of the orbit cone identity in
`TwistedParabolic.OrbitCones` to the geometric kernel. Write $H$ for the
minimal Iwasawa height and let $g=\delta x$ for the chosen representative
of a rational coset at index $I$. For each intermediate index $J$,
`Adelic.intermediateDiagonal` sums the diagonal kernel at $(g,g)$ with
coefficient
\[
 B(H(g)-t)_{I,J}\,
 \Gamma(H(g)-t,H(g)-H(gz))_{J,\mathrm{top}}
\]
over those cosets and then over $I$. Here $B$ is the signed relative dual
cone matrix. The triangular supports restrict the contributing indices
to $I\subseteq J$. The negative displacement in the second argument
makes the sum over $J$ the signed full dual cutoff at $H(gz)-t$,
by `translatedTerm_sum`.

Under `CutoffBoundsStatement`, `OrbitCones.finite_translatedTerm` on the
singletons $\{x\}$ and $\{z\}$ gives finite coset support for each
coefficient. `parabolicDiagonal_sum` therefore moves the finite sum past
the coset series. Interchanging the two finite sums gives
`shiftedDiagonal_eq_sum`. By `diagonal_conjugate_eq_sum` the same sum,
multiplied by $\omega(z)$, gives the diagonal with test
$g\mapsto f(zg\theta(z)^{-1})$ at $xz$ when the group scheme has affine
source.

The top term equals the unshifted diagonal since the diagonal entry of
$\Gamma$ is one. Erasing this term gives `properDiagonal`, the entire
shifted minus unshifted difference under the cutoff bounds. These
identities on adelic points make no assertion of separate integrability
or unfolding of the intermediate terms on a quotient.
