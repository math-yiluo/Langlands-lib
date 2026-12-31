# Integration from the strip mass comparison

`centralStripIntegration` proves `CentralStripIntegrationStatement`. It
uses `CentralSequence.integral_of_fibre_test` with the measurable set
$T\cap Y$ of finite positive mass. For its fibre mass $a$, extended by
zero off $p(B)$, it suffices to show $\int_H a\,d\nu=\mu(T\cap Y)$.

By `periodize_image` and the kernel strip hypothesis the sum over
$p(\Gamma)$ on the image equals $w=c\,1_W$. Invariance of $W$ gives
invariance of $w$ under $\Lambda$. Thus `periodize_target` identifies
the sum over $\Lambda$ with $E c\,1_W$ on $U=\Lambda p(B)$ and zero
elsewhere, where $E=[\Lambda\cap p(B):p(\Gamma)]$.
Using the strip-preserving representatives in `integral_periodize` now
gives
$$
[H:U]\int_H a\,d\nu = E c\,\nu(R\cap W) = [H:U]\,\mu(T\cap Y).
$$
The second equality is the assumed strip mass comparison. Cancellation
is valid in the extended nonnegative reals since the index is finite
and positive. This verifies the test and gives the integral identity
for all the functions in the statement.
