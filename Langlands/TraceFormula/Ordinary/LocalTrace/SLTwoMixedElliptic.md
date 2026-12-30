# Two independent Cartan cutoffs on the elliptic locus

Let $F$ be a nonarchimedean locally compact field, $G=\mathrm{SL}_2(F)$,
$E$ its elliptic locus, $K$ the integral subgroup, and $\pi$ a uniformizer.
Write $R_i=\|\pi\|^{-i}$, $q=|\pi^{-1}|_F$ for the Haar modulus and
$B_i=\{x:r(x)\le R_i\}$ for a Cartan ball. `Uniformizer.cartanPairs n m`
consists of the pairs $(x,y)$ such that $x\in B_n$ and $y^{-1}xy\in B_m$.

For Haar measure $dg$ and a choice of diagonal Haar measure giving the
units mass one, `measure_cartanPairs_bound` proves that some finite $C$
works for every pair of natural numbers $n,m$ in

$$
\int_{E\times G} 1_{B_n}(x)1_{B_m}(y^{-1}xy)\,dg(x)\,dg(y)
\le C(n+m+1)^3 |\pi^{-n}|_F |\pi^{-m}|_F.
$$

The result is a consequence of the two section estimates in
`SLTwoCartanIntersection` and the Cartan ball volume in `SLTwoCartanGrowth`.
`exists_mem_cartanBall` and `cartanBall_mono` give an exhaustion. Cover $G$
by the closed shells $R_{2k}\le r(y)\le R_{2k+2}$, allowing overlap at the
boundaries. On such a shell the two field scales of the section contribute
$q^{n+m-4k}$. The shell has measure at most
$(4k+5)q^{4k+4}dg(K)$. Multiplying cancels the $k$ in the exponent.

For $k\le n+m$ the remaining numerical factor is at most
$2(2n+1)(4k+5)\le20(n+m+1)^2$. Summing produces the cubic power.
For $k=n+m+j+1$ the elliptic section estimate gives instead
$2(1/2)^j(4k+5)\le20(j+1)(1/2)^j(n+m+1)^3$.
The series of these coefficients converges by geometric summation with a
linear factor. The proof takes $C$ to be
$dg(K)^2 q^4 (20+\sum_{j\ge0}20(j+1)(1/2)^j)$.
