# Central character in the split orbital Fourier integral for SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field with a
chosen uniformizer $\pi$. Write $G=\mathrm{SL}_2(F)$, $D$ for its diagonal
torus and $U$ for the norm-one units of $F$. Fix a circle-valued character
$\zeta$ of the matrix center. The decomposition `diagonalSplit` gives
$D\simeq\mathbb Z\times U$. Each central element has first coordinate zero
as used in `twist_center`.

`SplitParam` consists of continuous unitary characters of $U$ whose values
on the second coordinates of central elements agree with $\zeta$.
`splitCharacters` gives a bijection

$$
  \mathrm{SplitParam}(\zeta)\times\mathbb T
  \simeq \{\chi\in\widehat D : \chi|_{Z(G)}=\zeta\}.
$$

The circle is written `Unit → Circle`. The parametrization sends
$(\tau,a)$ to $(n,u)\mapsto \tau(u)a^{-n}$. The inverse restricts to $U$
and evaluates at $(1,1)$, inverting the latter value. `character_point`
proves the reconstruction in `twist_restrictUnits`.

With the normalized torus Haar and Weil quotient measures of
`kernelDistribution_fourier`, for spherical-weight Schwartz tests $f,g$
with the same central data, `kernelDistribution_fourierFiber` proves

$$
 J(f\otimes\bar g)=E(f,g)-\frac12
 \int_{\mathrm{SplitParam}(\zeta)\times\mathbb T}
             B(f,g;\tau,a)\,d\mu(\tau,a).
$$

Here $E$ is `ellipticTerm`, $B$ is `splitFourierDensity`, the sum of the two
mixed pairings of ordinary and width-weighted orbital Fourier coefficients,
and $\mu$ is `LatticeTorus.orbitMeasure` with one copy of probability Haar
measure for each compact label. The integral is absolutely convergent.
The formula keeps the elliptic term in geometric form.

This is an internal consequence of `SLTwoOrbitalFourier` and
`LatticeTorus.orbitMeasure_eq`. The auxiliary lemma
`integral_orbitMeasure_subtype` writes the measure for a subfamily of labels,
pushed forward by inclusion, as a subsum of the orbit measures. Domination
gives integrability. Expanding both integrals as sums, the omitted terms
vanish by the support hypothesis. `splitFourierDensity_center` supplies
that hypothesis for $B$.
