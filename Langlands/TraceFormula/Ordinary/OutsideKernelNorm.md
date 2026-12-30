# The compact norm under right translation

The square root of the parabolic modulus in scalar induction is what
makes right translation isometric. This calculation is a prerequisite
for applying the scalar inducing kernel to a unitary character as in the
torus contribution to Arthur, *A stable trace formula I*, §3, pp. 42–45.

Let $I$ be an Iwasawa chart, with $G=i(M)UK$, and put $P=i(M)U$.
For continuous $\phi$ satisfying $\phi(i(m)uy)=w(m)\phi(y)$,
`rightShift_covariant` gives the same law for $y\mapsto\phi(yg)$.
Assume second countable locally compact groups with the Borel structures,
Hausdorff $G$, and two-sided Haar measures on $G,M,U$. Take Haar measure
$dk$ on the compact group $K$. If $|w(m)|^2=\delta_P(m)$ for the
modulus of `I.ordinaryChart`, `norm_rightShift` proves
\[
 \|k\mapsto\phi(kg)\|_{L^2(K,dk)}
   =\|k\mapsto\phi(k)\|_{L^2(K,dk)}.
\]

## The modular character

`modular_eq` only needs two-sided Haar on the two factors $M,U$.
By `IwasawaChart.isHaarMeasure_levi`, the image of $dm\otimes du$ under
`leviHomeomorph` is left Haar on $P$. In these coordinates right translation
by $i(m)u$ takes
\[
 (n,v)\longmapsto (nm,\,\operatorname{Ad}(i(m))^{-1}(v)\,u).
\]
Right translation in each factor preserves its measure. The pushforward
under inverse conjugation multiplies $du$ by the Haar character of forward
conjugation, by `mulEquivHaarChar_smul_eq_comap`. This gives exactly
$\delta_P(m)$ as the scalar of the translated Haar measure on $P$,
hence as `Measure.modularCharacter` of $i(m)u$.

## The norm

Consequently $|\phi|^2$ transforms on the left by the modular character
of $P$. `lintegral_rightShift` applies
`CompactFactorization.lintegral_compact_mul_right_of_modular_hom` to the
closed inclusion of $P$ in $G$. The factorization supplied by the chart
suffices even when $P\cap K$ is nontrivial. Expressing the norm of
`restrictSection` via the nonnegative integral of the squared modulus
gives the conclusion for continuous sections.
