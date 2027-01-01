# An absolutely convergent Fourier pairing on the diagonal torus of SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field with
uniformizer $\pi$. Write $T$ for the diagonal torus in $\mathrm{SL}_2(F)$,
$K$ for `normOne F` and $dt$ for Haar measure on $T$ giving its unit
subgroup mass one. Use the Borel structure induced from the group.
The compact character $\chi\in\widehat K$ and $z\in U=(S^1)^{\{*\}}$
specify the character `π.twist χ z` whose value at `π.point n u` is
$\chi(u)z(*)^{-n}$. For a function $f$ on $T$ define `diagonalFourier` by

$$
 \widehat f(\chi,z)=\int_T f(t)\,(\pi.\mathrm{twist}\ \chi\ z)(t)\,dt.
$$

Let $\nu$ be left-invariant probability on $U$ and give
$\widehat K\times U$ its Borel structure. Use the measure $d\lambda$ of
`LatticeTorus.orbitMeasure`, the sum of copies of $\nu$ over $\widehat K$.
For $f,g$ each in $L^1(T)\cap L^2(T)$, `integral_diagonalFourier_pair`
proves integrability of the product on the left and the equality

$$
 \int_{\widehat K\times U}\widehat f(p)\overline{\widehat g(p)}\,d\lambda(p)
 =\int_T f(t)\overline{g(t)}\,dt.
$$

## Derivation

The measure and character formulas are consequences of `SLTwoDiagonalHaar`
and `SLTwoDiagonalCharacters`. For any invariant Borel probability $\mu$
on $K$, `diagonalHaar_eq_sum` pushes $\mu$ to the quotient by the trivial
subgroup and uses `torusHaar_eq`. Composing the two quotient maps with the
inverse trivial-quotient identification gives exactly the map
$u\mapsto\pi.\mathrm{point}(n,u)$ on each slice. Thus $dt$ is the sum of
the pushforwards of $\mu$. The index $n$ in Lean is written `n ()` for
`n : Unit → ℤ`.

This measure equality gives `hasSum_integral_point` for integrable functions
and `memLp_point` for restriction to each order slice. Multiplication by a
character preserves absolute integrability. Applying the integral sum and
`twist_fourier` yields `diagonalFourier_eq_transform` with the series of
`LatticeL2Fourier`.

Finally choose regular Haar probability on $K$ by normalizing on the whole
compact group. Apply the integral sum separately to the norms and squared
norms to obtain the summability hypotheses of `LatticeL2.integral_density`.
The product $f\overline g$ is integrable by Hölder, so one more application
of the same sum identifies its integral with the pairing of slices.
