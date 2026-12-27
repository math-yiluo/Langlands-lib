# Haar measure on the central quotient of the diagonal torus

This is an internal construction of the measure for the split diagonal Levi
of $\mathrm{SL}_2$. It transports the integer and unit coordinates of
`SLTwoDiagonalLattice` through the central quotient. Let $F$ be a
nontrivially normed ultrametric field with a chosen `Uniformizer` $\pi$,
$U$ its group of norm-one units, and $Z$ a subgroup of $U$. Write $D$ for
the diagonal torus of $\mathrm{SL}_2(F)$ and $i$ for the unit embedding.

`classPoint` sends $(n,uZ)$ to the class in $D/i(Z)$ represented by the
diagonal element with first entry $\pi^n u$. The integer $n$ is stored as
a function from the singleton `Unit` to $\mathbb Z$ for compatibility
with lattice Fourier analysis. `classPoint_mk` proves independence of the
representative. Each slice map $c_n$ is continuous, the maps together are
surjective, and $c_n(q)c_m(r)=c_{n+m}(qr)$. The continuous `classOrder`
descends from the discrete coordinate of `diagonalSplit`. Its fibre over
$n$ is exactly the range of $c_n$.

For Borel measures and a left invariant probability $\mu$ on $U/Z$,
`diagonalMeasure` is the sum of the pushforwards $(c_n)_*\mu$. Translation
permutes the summands by an integer shift and preserves their compact
coordinate measure. Each order fibre has measure one, and any compact set
meets only finitely many fibres by continuity of `classOrder`. For locally
compact $F$, the zero fibre is compact and has positive measure. Together
with translation invariance this gives positivity on nonempty open sets,
so the result is a Haar measure in Mathlib's sense.

`integrate_slices` applies also to general $\mu$. For a continuous complex
function whose pullbacks to each slice are integrable, summability of the
slice integrals of its norm implies integrability on the whole quotient.
The sum of its slice integrals then equals its integral for `diagonalMeasure`.
Both assertions follow from the integration rules for countable sums of
measures and for pushforward along each $c_n$.
