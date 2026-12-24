# Homogeneous polynomiality of signed cone volumes

For two families of real linear forms $a_i,w_i$ on a finite-dimensional real
normed space $E$ with additive Haar measure $m$, `ConeIntegral.signedVolume`
is the complex integral
\[
 V(x) = \int_E \prod_i \big(1_{a_i(h)>0}-1_{w_i(h)>x_i}\big)\,dm(h).
\]
Strict inequalities fix the value at a wall. This auxiliary definition isolates
the unweighted case of `Langlands.Analysis.ConeIntegral.coneIntegral`, used to
integrate truncation cutoffs. It permits any normalization of $m$.

`signedVolume_mem_homPol` assumes that each mixed system $M_S$ using $a_i$
on $S$ and $w_i$ elsewhere is bijective, that the support of the integrand
is bounded for every $x$, and that a single linear form is strictly negative
on every $M_S^{-1}e_i$. It places $V$ in the complex span of products of
exactly $\dim_{\mathbb R} E$ real linear forms on the displacement space.
The zero polynomial is allowed.

The proof applies `coneIntegral_isPolyExpWithin` with constant factor one
and zero exponent. Each resulting exponent vanishes, so the sum is polynomial.
Positive simultaneous dilation of $x$ and $h$ preserves both tests, and the
Haar change of variables gives $V(tx)=t^{\dim E} V(x)$ for $t>0$.
`Langlands.Analysis.mem_homPol_of_pos_smul` extracts the specified homogeneous
component by comparing coefficients of polynomials in $t$ agreeing on the
positive real axis. If the specified degree exceeds the initial bound, that
comparison forces the function to vanish.
