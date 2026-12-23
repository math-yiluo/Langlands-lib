# Normalized Levi restriction on the full adelic group

For an inducing form $\phi$, `leviAt` sends an adelic group element $g$ to the class in $L^2([M])$ represented by

$$
m\longmapsto e_{-\rho_P}(l(m))\,\phi(j(m)g).
$$

Here $l$ and $j$ are the maps of the Levi into the parabolic and the ambient group, $e$ denotes `parameterPower`, and $\rho_P$ is `halfModulusParameter`. The quotient and its measure are canonical. This extends `leviSection` from the Iwasawa compact subgroup.

The construction follows from the transformation law of `normalizedLeviValue`. Moving a radical element past a Levi element by conjugation preserves the radical, under which $\phi$ is left invariant. Multiplicativity of the weight then gives the identity of `leviAt_iwasawa` for a radical element $u$, Levi element $b$ and compact element $k$.

$$
\operatorname{leviAt}(\phi,u j(b) k)
 = e_{\rho_P}(l(b))\,\pi_0(b)\operatorname{leviSection}(\phi,k).
$$

The proof uses `canonicalL2RightAction_ae_eq` to realize the translation in the quotient. This gives square integrability at every adelic argument by Iwasawa decomposition, independently of the chosen coordinates.

For `continuous_leviAt`, radical-first multiplication is a quotient map by `IsIwasawaCompact.isClosedMap_mul`, surjectivity and the homeomorphism `ParabolicIwasawaMeasure.coordinates`. The formula is continuous in these coordinates because the compact section is norm continuous and the isometric Levi action has continuous orbits. This proves continuity in the Hilbert norm on the entire group.
