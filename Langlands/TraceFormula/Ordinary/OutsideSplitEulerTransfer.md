# Moving finite Euler factors into the chamber operators

J. Arthur, *A stable trace formula I. General expansions* (2002), §3,
pp. 42–45 and 47–49, uses the ordered opposite-parabolic ratios (3.7)
and their chamber limits (3.8) in passing from (3.14) toward (3.15).
For the diagonal torus of split SL₂ this module changes the finite set
$V$ of exceptional places to $S\supseteq V$ before taking the chamber
limit. It gives a concrete operation on supplied chamber operators.
It does not identify the result with an independently constructed family
of local intertwining operators.

For a Hecke character $\chi$, scale $k\ne0$ and root coordinate $t$,
`addedRatio` is

$$
 b_{V,S}(t)=\prod_{v\in S\setminus V}
 \frac{L_v(0,\chi_v|\cdot|_v^{ikt})}{L_v(1,\chi_v|\cdot|_v^{ikt})}.
$$

`Hecke.factor` identifies the Euler blocks used here with the finite Tate
factors. For a real twist $x$, set $t=\operatorname{coord}(x,2)=2x$.
In chamber $Q$, `addedFamily` takes the quotient of the shifted product
at $t+\Lambda(\operatorname{restrictedRoot}(2))/2$ by its base value at
$t$. The pair is $(\chi^{-1},-1/2)$ for $2\in Q$ and $(\chi,1/2)$
otherwise. This is the ordering in `normalizingFamily_eq`.
`Upper.transferOperators` multiplies each operator by this scalar on its
own section space. Disjoint union of differences of nested sets and
multiplicativity of the half-shift give `transferOperators_trans`.

`ratio_add_places` compares the chosen partial L-function at $S$ to the
one at $V$ depleted by $S\setminus V$. They have the same Euler product.
`HasEulerProduct.ratio_eq` gives equality of ratios on the common regular
domain by uniqueness of meromorphic germs. `PartialL.ratio_deplete` and
nonvanishing of the ratio at $S$ allow cancellation there. Thus the
ratio at $V$ is the ratio at $S$ times $b_{V,S}$. The root coordinate
belongs to this open domain almost everywhere for any additive Haar
measure on the full line by `ae_regularSet` and `regular_coordinate`.
The half-shift stays in the domain near zero. Applying this to both
ordered pairs proves `ae_normalizing_mul` simultaneously for all chambers.

At a fixed radius with a norm-one test and ambient Haar measure,
`prelimitTrace` is the trace of the mixed sum composed with the test
action. For each supported class, almost every twist gives eventual
equality of these traces along `approach roots axis` when passing from
$V$ to $S$ with the transferred operators. Equality of image filters
gives equality of `limUnder` values, so `mixedAtPairing_transfer` holds
as an equality of the defined sums of integrals without a convergence
hypothesis.

For actual convergence take `HasAxisRaysAt` for the original operators
and suppose the visible classes are unramified outside $V$.
`ae_transfer_limit` uses `mixedTrace_limit` on the original test block
to give a common limit almost everywhere for each visible class. With
the torus cocharacter basis and maximal compact hypotheses,
`transferred_absolute` transfers classwise integrability and summability
of integrals of norms from `mixedAt_absolute`. The finite visible set
allows simultaneous comparison there. Elsewhere the test action vanishes
at every twist. This yields integrability of the class sum and the
exchange of sum and integral at $S$ without a second ray comparison.
