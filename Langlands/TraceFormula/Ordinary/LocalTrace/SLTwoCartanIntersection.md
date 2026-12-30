# Intersections of two Cartan balls under conjugation

Write $B_n$ for `Uniformizer.cartanBall` of radius $R_n=\|\pi\|^{-n}$,
where $\pi$ is a uniformizer in a nonarchimedean locally compact field.
Put $q=|\pi^{-1}|_F$ with the Haar modulus, and let $K$ be the integral subgroup.
`Uniformizer.cartanIntersection` is the set

$$
A_{n,m}(y)=\{x\in B_n:y^{-1}xy\in B_m\}.
$$

With torus units of mass one and arbitrary group Haar measure $dg$,
`measure_cartanIntersection_le` gives, for $r(y)\ge R_k$,

$$
dg(A_{n,m}(y))\le 2(2n+1) q^{n+m-2k}dg(K).
$$

For $k=2(n+m+j+1)$ and $r(y)\ge R_k$, `measure_cartanIntersection_far_le`
gives a sharper bound over the elliptic locus $E$,

$$
dg(A_{n,m}(y)\cap E)\le 2(1/2)^j q^{n+m-2k}dg(K).
$$

Lean writes the scale factor in both inequalities as
$|\pi^{-n}|_F\,|\pi^{-m}(\pi^k)^2|_F$.

These estimates follow from `pivot_conjugate` and `measure_pivotBox_le`.
An integral change of basis depending only on $y$ preserves Haar measure
and the Cartan radius. In this basis write the entries of $x$ as $a,b,c,d$.
Then $\|c\|r(y)^2\le R_m$, while all four entries have norm at most $R_n$.
The identity $a(d+b)-(a+c)b=1$ forces either $a$ or $a+c$ to have norm
at least $R_n^{-1}$. The upper shear with parameter one replaces $a$ by $a+c$
and preserves $c$ and the radius. Two translates of a pivot box suffice.
Its pivot heights range from $-n$ to $n$ in lattice steps, giving mass
$2n+1$ by `measure_height_segment`.

For the elliptic estimate take $R=R_{n+m}$ and $\varepsilon=\|\pi\|^{j+1}$.
Then $R^2\le\varepsilon^2 r(y)$. The inequality `mem_ellipticBox_of_bounds`
puts $a$ within $\varepsilon$ of a sign. This implies $a\ne0$, so the
original pivot works throughout the section. The two corresponding torus
balls have total mass at most $2(1/2)^j$ by `measureReal_diagonalBall_le`.
Keeping the original bounds on $b,c$ gives the claimed saving.
