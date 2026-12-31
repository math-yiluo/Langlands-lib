# A rational elliptic point without a special prenorm

`pairExpansionUnitaryExample` proves `PairExpansionUnitaryExampleStatement`.
It constructs a twisted group over $\mathbb Q$ for which the identity is
quasi-semisimple and elliptic, the twist satisfies `SplitRegular`, and no
special prenorm exists. It also gives the conditional consequence for the
Library formulation of Labesse (2004), Theorem V.3.2.

## Two Galois actions

Write $K=\overline{\mathbb Q}$ and $P=\operatorname{diag}(1,1,1,-1)$.
Let $J$ be the antidiagonal matrix with successive antidiagonal entries
$1,-1,1,-1$. The proof uses `pairExpansionUnitaryArithmetic` to obtain a
quadratic field embedded in $K$, two Hermitian forms with inverse Gram
matrices $P$ and $iJ$ under this embedding, and a locally constant predicate
$\varepsilon$ detecting nontrivial restriction to the quadratic field.
Here $i^2=-1$. The same result supplies $\sigma$ and $a$ with
$\varepsilon(\sigma)$, $\sigma^2=1$, $a^4=-1$ and $\sigma(a)a=1$.

`split_form` applies `pairExpansionUnitarySplitting` to each form. The
resulting connected reductive groups $G,H$ have geometric charts $e,f$
into $\mathrm{SL}_4$. For a matrix $X$ in either chart, the image $Y$
under $\tau$ is $\tau(X)$ when $\varepsilon(\tau)$ is false. Otherwise
it satisfies

$$Y A\,\tau(X)^t=A,$$

where $A=P$ for $G$ and $A=J$ for $H$. Cancelling $i$ gives this second
formula for $H$. The predicate `Acts` records both cases on points of the
geometric group schemes.

## Descent and the chart

The upper triangular Borel in the second chart is Galois invariant.
Entrywise action preserves the zero entries, and $J\tau(X^{-1})^t(-J)$
is upper triangular for upper triangular $X$. Descent of this Borel gives
quasi-splitness of $H$.

In the first chart `exists_duality` realizes the automorphism $\varphi$
with $\varphi(X)P X^t=P$. Nonsingularity gives uniqueness of the left
factor. Transposition proves involutivity, and $\tau(P)=P$ shows that
$\varphi$ commutes with both Galois actions on the first chart. The proof
descends the transported automorphism to $\theta$ on $G$. Density of
geometric points upgrades the involution identity to the scheme identity
needed by `twistedStableBorelPair`. Transport of the stable Borel pair
proves quasi-semisimplicity at the identity. In these coordinates the full
geometric centralizer is exactly the locus $XPX^t=P$.

The geometric isomorphism from $G$ to $H$ uses the common matrix chart.
The matrix $R=aPJ^{-1}$ has determinant $-a^4=1$ and satisfies $RJ=aP$.
In the nontrivial restriction case, multiplying the two formulas for $Y$
shows that conjugation by $R$ carries the second action to the first.
In the other case the actions coincide. Hence the cochain taking the
value $R$ on the nontrivial coset and $1$ elsewhere is locally constant
and satisfies group descent. `pinned` uses `exists_pinnedTwist` and the
cochain identities of `InnerFormCochain` to construct the twisted inner
form while retaining this prescribed cochain in source coordinates.

## Consequences

`pairExpansionUnitaryChart` applies `pairExpansionUnitary` with the first chart, the chosen
$\sigma,a$ and the computed centralizer. This gives ellipticity,
`SplitRegular` and failure of special prenorm existence. The chart theorem
also retains the geometric isomorphism and the matrix formulas. The
fourth-power bound from `SpecialPrenormObstruction.unitary_commutant`
kills every central cocharacter because every geometric point of the
multiplicative group has a fourth root. Hence the real character dual is
trivial. Injectivity of the logarithm on the positive centre in
`splitCentreStatement` makes the positive twisted centre trivial as well.

`pairExpansionUnitaryExample` applies the proposed universal existence
condition to this identity to refute `PairExpansion.EllipticPrenorms` in
universe zero. `PairExpansion.ellipticPrenorms_of_pairExpansion` gives the
conditional negation of the expansion by detection of the omitted rational
contribution. `rationalExpansion`, `ellipticIndex` and `specialPairs`
discharge three inputs. The five hypotheses on homogeneous measures,
orbital signs, orbital Poisson summation, special measures and special
comparison remain in the implication. The proof makes no unconditional
claim about the trace identity.
