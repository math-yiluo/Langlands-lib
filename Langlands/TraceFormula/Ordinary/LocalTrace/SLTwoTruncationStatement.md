# Convergence and the constant term of the truncated kernel for SL₂

Sources (page numbers are the printed ones):

- James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
  (`arthur-1991-local-trace-formula`, SHA-256
  `5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`): the
  kernel (2.1) on p. 16; the truncated kernel (3.3) on p. 21;
  Proposition 4.5 on p. 34, (6.5) and Proposition 6.1 on p. 46,
  (12.13) on p. 92 and (12.16) on p. 94.
- James Arthur, *A stable trace formula III. Proof of the main theorems*,
  Ann. of Math. 158 (2003) (`arthur-stable-trace-formula-III`, SHA-256
  `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
  p. 74: the central data $Z$, $\zeta$ and the test $f_1\times\bar f_2$.

## The statement

`SLTwoLocalTruncationStatement` is the following assertion, for every
universe level of the field. Let $F$ be a nontrivially normed field with an
ultrametric absolute value, locally compact and of characteristic zero,
that is a nonarchimedean local field of characteristic zero. Give
$SL_2(F)$ (`SpecialLinearGroup (Fin 2) F`) Mathlib's topology and its Borel
σ-algebra, and let $dg$ be a Haar measure on it. Let $Z=\{\pm1\}$ be the
centre (`Subgroup.center`), $\nu$ the image of $dg$ on $SL_2(F)/Z$, and
$\zeta:Z\to S^1$ a character. Let $f_1,f_2:SL_2(F)\to\mathbb C$ be locally
constant, compactly supported, and $\zeta^{-1}$-equivariant
($f_i(zx)=\zeta(z)^{-1}f_i(x)$, the Library's `IsEquivariant`). Then:

1. For all $x,y$, the function $u\mapsto f_1(xu)\overline{f_2(uy)}$, read on
   $SL_2(F)/Z$ through the representatives of the cosets (`onQuotient`), is
   integrable for $\nu$: the kernel
   $K(x,y)=\int_{SL_2(F)/Z}f_1(xu)\overline{f_2(uy)}\,d\nu(u)$ of the module
   `Kernel` converges absolutely.
2. For every $T\in\mathbb R$, the function $x\mapsto K(x,x)\,u(x,T)$ on
   $SL_2(F)/Z$ is integrable for $\nu$, with $u(x,T)$ the truncation of
   `SLTwo.truncationData F`: the truncated kernel $K^T(f)$ (3.3) converges
   absolutely.
3. For every $\delta>0$ there is a complex number $c$ such that
   `HasConstantTerm (lattice F) (regionFilter (lattice F) root δ) K c`
   holds for $K(T)=K^T(f)$ (`truncatedKernel ν ν (truncationData F) f₁ f₂ T`):
   on the lattice $\mathfrak a_{M_0,F}$, $K^T(f)$ differs from an
   exponential polynomial $\sum_\chi p_\chi(T)\chi(T)$, with finitely many
   characters $\chi$ of finite order and polynomial coefficients, by a
   function tending to $0$ as $|T|\to\infty$ with $\delta|T|\le 2T$, and $c$
   is its constant term $p_1(0)$. For $0<\delta\le 2$ this is convergence
   on the positive lattice tail. For $\delta>2$ only zero lies in the
   region, making the limit condition vacuous.

The file states this and does not prove it.

## Relation to the source

STF III uses an induced central torus. Here $Z$ denotes the finite centre,
and the paired test convention comes from STF III. The formula for these
tests follows from the group integral of Arthur (1991).
Since $Z$ is finite and $\nu$ is the image of $dg$, an integral over
$SL_2(F)/Z$ of a $Z$-invariant function against $\nu$ is its integral over
$SL_2(F)$ against $dg$. The integrands in 1 and 2 are $Z$-invariant: the
factors $\zeta(z)^{-1}$ and $\overline{\zeta(z)^{-1}}$ cancel because
$|\zeta(z)|=1$, and $u(zx,T)=u(x,T)$ because $\pm1\in SL_2(\mathcal O_F)$.
So $K(x,y)$ is Arthur's kernel (2.1) for the test
$f_1\otimes\bar f_2\in C^\infty_c(G(F)\times G(F))$, and $K^T(f)$ is his
truncated kernel (3.3); as $A_G=1$ for $SL_2$, the integral in (3.3) runs
over $G(F)$. The tests $f_1$, $f_2$ are in the Hecke algebra of $SL_2(F)$,
where Arthur's results apply.

- Parts 1 and 2 are the convergence Arthur uses in §§2–3: $f_1$, $f_2$ are
  bi-invariant under an open compact subgroup, so $K(x,x)$ is locally
  constant in $x$, and $u(\cdot,T)$ is the characteristic function of the
  compact set $K\{\mathrm{diag}(a,a^{-1}):|\log\|a\||\le|T|\}K$.
- Part 3 is Proposition 4.5 combined with (6.5) and Proposition 6.1.
  Proposition 4.5 gives, for each $\delta>0$, constants $C,\varepsilon>0$
  with $|K^T(f)-J^T(f)|\le Ce^{-\varepsilon\|T\|}$ for $d(T)\ge\delta\|T\|$;
  for $p$-adic $F$, by (6.5) and Proposition 6.1, $J^T(f)$ is an exponential
  polynomial in $T\in\mathfrak a_{M_0,F}$ with characters of finite order. For
  $SL_2$, $d(T)=2|T|$ on the line by the Weyl translates on p. 20.
  In the chosen upper triangular chamber $d(T)=\alpha(T)=2T$, and the
  norm on $\mathfrak a_0=\mathbb R$ is a multiple of $|T|$; since the
  statement is asserted for every $\delta>0$, the choice of norm does not
  matter.

The absolute value of $F$ is a positive power $|\cdot|_F^s$ of the
normalized one. The module `SLTwoTruncation` measures $H_0$ and $T$ with
$\|\cdot\|$, which multiplies Arthur's parameter by $s$. An exponential
polynomial in $T/s$ on the lattice $s\,\mathfrak a_{M_0,F}$ is an
exponential polynomial in $T$ with the same constant term, so part 3 is
equivalent to the statement with Arthur's normalization.

By part 3 and the uniqueness of the constant term (the statement
`UniqueConstantTermStatement` of the module `ConstantTermUniqueStatement`,
whose hypotheses hold for the lattice $\mathfrak a_{M_0,F}$, the single root
$\alpha$ and $0<\delta<2$, with $T_0=1$), the value
`localDistribution ν ν (truncationData F) (lattice F) root δ f₁ f₂` of the
module `Kernel` is the preliminary constant term $\widetilde J(f_1\times\bar f_2)$
of every exponential polynomial asymptotic to $K^T(f)$. This also holds at
$\delta=2$ by the identical filter for $\delta=1$. The statement itself
asserts existence in part 3. Obtaining the final $J$ used in STF III
(6.3)–(6.4) requires removing proper-parabolic contributions as in
Arthur (1991), (12.13) and (12.16).
