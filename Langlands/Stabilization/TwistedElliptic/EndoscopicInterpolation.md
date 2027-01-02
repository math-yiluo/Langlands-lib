# Prescribing orbital integrals in the central form

`EndoscopicInterpolationStatement` is a local analytic step toward simultaneous matching in `CorrectedEllipticStabilization`. It uses the central form and signed stable integral of `EndoscopicOrbital`, the target side of Labesse (2004), §V.4. The support and interpolation assertions are internal consequences of this setup.

For a rational point $p$ with orbital data $m$, a complex number $b$ and any neighbourhood $U$ of the identity in the adelic group, the first assertion prescribes $m(g)=b$ with $g$ a test on the central form supported in the image of $U$ under the chart at $p$. Here support is the set where the function is nonzero. `OrbitalData.endpoint` gives the point of the central form evaluated by the integrand.

For a finite family $(p_i,m_i,b_i,U_i)$ the second assertion gives a single test. Its integral at any $r$ equals $\sum_{i\in s} b_i$ whenever $r$ has the same integrals on all tests as $m_i$ for each $i\in s$, and `OrbitalData.Avoids` holds for every remaining index. Avoidance means that all endpoints of $r$ lie outside the indicated chart image. Taking $s$ empty gives vanishing. The statement leaves the choice of neighbourhoods and the verification of these two conditions to the application.
