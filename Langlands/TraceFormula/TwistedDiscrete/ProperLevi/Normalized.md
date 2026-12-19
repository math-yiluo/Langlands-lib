# The proper Levi remainder in the normalized expansion at $X=0$

Source: C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, printed pp. 1205–1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

## Mathematical content

Mœglin–Waldspurger select the part $\pi_{\mathrm{disc},\nu}(c^V)$ of the discrete
spectrum with infinitesimal character $\nu$ and spherical character $c^V$, twist by
$\lambda\in i\mathcal A^*_{\tilde G}$, and take
$$I_\nu(c^V,X,f)=\int_{i\mathcal A^*_{\tilde G}}
\operatorname{tr}\pi_{\mathrm{disc},\nu,\lambda}(c^V)(f)\,e^{-\lambda(X)}\,d\lambda ,$$
whose discrete part is the value at $X=0$. The module
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder` writes the $t$-discrete
term as the expansion over the Levi classes: the selected trace for the class $M=G$ plus
the remainder $R$ of the proper classes. This module applies the selection, the twist by
$\lambda$ and the Fourier coefficient at $X=0$ to every term of that expansion, with the
same test and the same $\lambda$ in all terms, and proves that the result separates as
`DiscreteTermSeparation` requires.

The setting is that of `Langlands.TraceFormula.TwistedDiscrete.SelectionFourierCoefficient`:
the group `G` plays the role of $G(\mathbb A)^1$, a finite-dimensional real inner product
space `V` that of $\mathfrak a_{\tilde G}$, a test is an integrable `F : G × V → ℂ`, and the
height character $\lambda_p(a)=e(-\langle a,p\rangle)$ acts through
`heightTwistedOperator`: $\pi_{\lambda_p}(F)=\rho(\hat F(p,\cdot))$ with
$\hat F(p,g)=\int_{\mathfrak a}e(-\langle a,p\rangle)F(g,a)\,da$ (`heightFourier`).

## Main declarations

### The selection by $\nu$ and $c^V$

- `selectedSpan_selectedParts`: for the selected isotypic parts `selectedParts` of
  `Langlands.TraceFormula.TwistedDiscrete.Selection`, the closed span `selectedSpan` on
  which the expansion compresses is `selectedSubspace`, the closure of the sum of the
  selected discrete summands, cuspidal or residual. Instantiating the sets `S` and
  `ProperTerms.selected l` of the expansion by `selectedParts` thus compresses every
  term onto $\pi_{\mathrm{disc},\nu}(c^V)$ of its space.
- `selectedSubspace.completeSpace`: the selected subspace is closed, hence complete.
- `weightedTrace_independent_selected`: the independence of the weighted traces
  (`weightedTrace_independent`: $A=M_{P'|P}(0)$ a unitary intertwiner, the transport
  $T'A=BT$ of $\gamma_\omega$ and the cocycle $M'B=AM$) for the selected subspaces of
  the two spaces. No hypothesis on the selected spans remains: $A$ carries the selected
  subspace of $\rho$ onto that of $\rho'$ (`selectedSubspace_map_linearIsometryEquiv`).

### The twist by $\lambda$ and the Fourier coefficient at $X=0$

- `FourierInput μ hρ hm hF hFh h0 W U e`: the domination input of one term, on a closed
  subspace $W$ with a Hilbert basis $(e_j)$ and for its twisted operator $U$: the
  compressions $P_W\pi_{\lambda_p}(F)U$ are trace class for every $p$, the compression
  $P_W\rho(F(\cdot,0))U$ is trace class, and
  $\sum_j\int|\langle e_j,\pi_{\lambda_p}(F)Ue_j\rangle|\,dp<\infty$.
- `FourierInput.integral_trace`: under this input, with $(e_j)$ countable,
  $p\mapsto\operatorname{tr}(P_W\pi_{\lambda_p}(F)U)$ is integrable and
  $$\int\operatorname{tr}(P_W\pi_{\lambda_p}(F)U)\,dp=\operatorname{tr}(P_W\rho(F(\cdot,0))U).$$
  The integrability follows from the trace in the basis, a series of integrable diagonal
  coefficients whose integrated norms are summable
  (`KernelDiagonal.integrable_tsum_of_summable_integral_norm`); the value is
  `integral_fourierChar_mul_operatorTrace` at $X=0$ (Fubini over the basis and Fourier
  inversion along the height). This is the convergence of the $\lambda$-integral and the
  interchange of the integral with the trace, for each term.
- `fourierInput_of_finiteDimensional`: on a finite-dimensional $W$ with a finite basis the
  domination input holds: every compression has finite rank, and each diagonal
  coefficient is integrable because the height Fourier transform of $F$ is integrable.
- `integral_weighted_sum`: a finite weighted sum of integrable functions is integrable,
  and its integral is the weighted sum of the integrals. This interchanges the
  $\lambda$-integral with the finite sum over the classes $(M,u)$.

### The remainder and the expansion at $\lambda$

- `ProperTerms.aestronglyMeasurable`: the orbit maps of the representations of the
  proper terms are measurable.
- `ProperTerms.compressionAt P i hF p`: the compression of
  $\pi_{\lambda_p}(F)\,M_{P|u.P}(0)\,\gamma_\omega$ to the selected span of the class
  $i=(M,u)$.
- `ProperTerms.remainderAt P hF p`:
  $$R_{\lambda_p}(F)=\sum_{(M,u)}w(M)^{-1}|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}
  \operatorname{tr}\bigl(P_{S_M}\pi_{\lambda_p}(F)M_{P|u.P}(0)\gamma_\omega\bigr),$$
  with the coefficients of `LeviDatum.coefficient`.
- `ProperTerms.integral_remainderAt`: if every proper term satisfies the domination input,
  $\lambda\mapsto R_\lambda(F_f)$ is integrable and its integral is `ProperTerms.remainder`
  for the slices $F_f(\cdot,0)$.
- `expansionAt LG hρ hm U S P hF p`: the selected trace of $\pi_{\lambda_p}(F)U$ for the
  class $M=G$ (weighted by its coefficients) plus $R_{\lambda_p}(F)$.
- `discreteTermSeparation_fourier`: with the domination input for the class $M=G$ and
  every proper term, and with $M=G$ described as in `discreteTermSeparation_expansion`
  (`LG.MF = GF`, `LG.aG = ⊤`, $\theta$ preserving $G(F)$),
  $$\text{`DiscreteTermSeparation`}\Bigl(f\mapsto\int\text{`expansionAt`}(F_f)(p)
  \,dp,\ R(F_\cdot(\cdot,0)),\ f\mapsto\rho(F_f(\cdot,0)),\ U,\ S\Bigr):$$
  for every test the compression of $\rho(F_f(\cdot,0))U$ to the selected span of $S$ is
  trace class, and the Fourier coefficient at $X=0$ of the expansion is its trace plus
  the remainder $R$ of the slices. The proof computes the integral term by term
  (`integral_weighted_sum`, `FourierInput.integral_trace`,
  `ProperTerms.integral_remainderAt`) and applies `discreteTermSeparation_expansion`.
- `discreteTermSeparation_fourier_of_finiteDimensional`: the same conclusion when the
  selected spans of all classes are finite-dimensional, with no domination hypothesis
  (Hilbert bases from `exists_hilbertBasis`, finite by linear independence).

## Normalization

The slice $F(\cdot,0)$ is the normalized test of Mœglin–Waldspurger at $\lambda=0$: for
$b$ on $\mathfrak a$ with $\int b=1$, `heightTwistedOperator_normalized_zero` of
`SelectionFourierCoefficient` identifies $\pi_{\lambda=0}(F(\cdot,0)\otimes b)$ with
$\rho(F(\cdot,0))$. The central factor
$j(\tilde G)^{-1}=|\det(\theta-1\mid\mathfrak a_G/\mathfrak a_{\tilde G})|^{-1}$
(`centralDeterminant` of `SelectionNormalization`) multiplies every term alike and is
absorbed in the test: the operators are linear in $F$. It is kept apart from the
determinants $|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|$ of the coefficients.

## Hypotheses retained

The module proves the interchange of the $\lambda$-integral with the finite sum over the
classes and, under `FourierInput`, with each trace. It takes as hypotheses:

1. `FourierInput` for the class $M=G$ and for every proper class in
   `discreteTermSeparation_fourier`. By `fourierInput_of_finiteDimensional` it reduces to
   the finite dimensionality of the selected spans, the hypothesis of
   `discreteTermSeparation_fourier_of_finiteDimensional`. For tests of fixed $K$-type,
   Harish-Chandra's finiteness theorem (finitely many automorphic representations of
   given $K$-type and infinitesimal character, each of finite multiplicity) gives this
   finite dimensionality; this file does not prove it.
2. The hypotheses of `ProperTerms` and of `weightedTrace_independent` (the completed
   spaces and their realizations, the unitary realizing $\gamma_\omega$, the unitary
   intertwiner $M_{P|u.P}(0)$, the transport and cocycle relations), as in
   `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder`.
3. On the tests: `F f` integrable on $G\times\mathfrak a$, its height Fourier transform
   integrable, and $F_f(g,\cdot)$ continuous at $0$ for almost every $g$, as in
   `integral_fourierChar_mul_operatorTrace`.
