# Volume correction and continuous extension on SL₂

Use the Cartan Schwartz space, Haar measures and uniformizer of
`SLTwoSchwartzTruncation`. The measure on the height line is Lebesgue
measure divided by the lattice step. For two tests with the same
central character, `schwartzDistribution` subtracts half the diagonal
torus integral of `orbitalProduct` from `schwartzConstant`.

`schwartzDistribution_eq_volumeGeometricSide` gives the formula

$$
J(f_1, f_2)=e(f_1,f_2)-\tfrac12\int_T J_T(\gamma,f_1\otimes\overline{f_2})\,dt,
$$

where $e$ is the elliptic contribution and $J_T$ is `volumeOrbital`.
This implements the rank-one volume correction of `SLTwoVolumeWeight`.
The left side uses the explicit asymptotic coefficient proved in
`SLTwoSchwartzTruncation`. `volumeExpansion` identifies the same right
side with `volumeDistribution` defined via selection of the constant
term when $0<\delta\le 2$ and uniqueness holds for the lattice at
parameter one.

The proof uses Fubini twice on the two split densities controlled by
`SLTwoSchwartzDensity`. Their slices are integrable for almost every
$\gamma$. Moving the discriminant outside the inner integrals gives
integrable torus functions and identifies their integrals. The
unweighted terms now cancel. This argument only needs almost-everywhere
control of the slices.

Joint continuity follows from continuity of `schwartzConstant` and
continuity in $L^1$ of the split density. With a smooth central character,
`schwartzDistribution_of_hecke` identifies every continuous scalar
formula that agrees with this volume side on pairs of Hecke tests.
`volumeDistribution_of_hecke` gives the corresponding assertion for the
selected distribution with the same uniqueness and parameter hypotheses
as `volumeExpansion`. Both use the dense product of the two central
Hecke inclusions. The extension concerns pairs of tests.
