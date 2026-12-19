# The translate estimate on the selected discrete part

Module `Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateStatement` contains one
`Prop`-valued definition, `LevelSelectedTranslateEstimateStatement`, and no theorem. This file
states the analytic estimate below and does not prove it.

## Statement

The data are:

- a number field $F$ and a connected reductive group $G$ over $F$ (`IsConnectedReductive G`,
  with `[IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]`), smooth of relative dimension $d$
  (`hsmooth`); $\rho$ is the right regular representation `canonicalL2RightAction` of
  $G(\mathbb A)$ on $L^2$ of the canonical automorphic quotient;
- an infinitesimal character `ν : CanonicalInfinitesimalCharacter F G hsmooth` (a character of
  the centre of the complex enveloping algebra of the Lie algebra of $G(F_\infty)$), open
  subgroups $L_p$ of $G(F_p)$ for the finite places $p$, a finite set $V$ of finite places and a
  function $c : G(\mathbb A)\to\mathbb C$;
- a function $f_\infty : G(F_\infty)\to\mathbb C$ that is smooth for the Library's Lie group
  structure on $G(F_\infty)$ (`ContMDiff` for `InfiniteAdelicGroupPoints.smoothChartedSpace`)
  and has compact support, and Schwartz–Bruhat functions $f_p$ on $G(F_p)$.

Let $f$ be `restrictedAdelicTest L V finf fs`, that is
$f(x)=\mathbf 1[x_p\in L_p\ \text{for all}\ p\notin V]\,f_\infty(x_\infty)\prod_{p\in V}f_p(x_p)$,
and let $D$ be `space (levelSelectedParts hG hsmooth ν L V c)`, the closed span of the isotypic
parts of $\rho$ selected by $\nu$, by the level $K^V=\prod_{p\notin V}L_p$ and by the spherical
character $c$ on $G(\mathbb A^V)$ (module `CanonicalSelectedTerm`). If $f$ is integrable for
Haar measure on $G(\mathbb A)$, the statement asserts `HasTranslateEstimate ρ haar D f`
(module `SelectedTrace`): there are integrable functions $a_n$, an exponent $e$ and constants
$B,C\ge0$ such that, for every $n$, the translate space of $a_n$ in $D$ (the vectors of $D$
satisfying every finite linear relation among the left translates of $a_n$) has dimension at
most $B(n+1)^e$, and $\int|f-a_n|\le C/(n+1)^{e+2}$.

## Use

The trace identities `levelSelectedTerm_eq`, `levelSelectedTerm_hasSum` and
`levelSelected_separation` of `CanonicalSelectedTerm` take this estimate for the restricted test
as their hypothesis `he`. Given `LevelSelectedTranslateEstimateStatement`, they hold for every
restricted test with smooth compactly supported archimedean factor: the compression of
$R(f)\circ U$ to $D$ is trace class and its trace is the sum, over the selected isotypic parts
fixed by $U$, of the traces on their $K^V$-fixed vectors.

## Why the estimate holds

The following argument is the standard one; it uses Harish-Chandra's finiteness theorem and the
Fourier expansion of $f_\infty$ along a maximal compact subgroup $K_\infty$ of $G(F_\infty)$.

1. *The level.* The set $A=\{x : x_p\in L_p \text{ for all } p\notin V\}$ is a closed subgroup of
   $G(\mathbb A)$. If it has Haar measure zero, $f=0$ almost everywhere and $a_n=0$ works: the
   translate space of $0$ is $\{0\}$. Otherwise $A$ is open (Steinhaus); if $f$
   is not zero almost everywhere, its integrability forces the factor of $A$ outside $V$ to be an
   open subgroup of finite measure of $G(\mathbb A^V)$, hence compact. The $f_p$ for $p\in V$ are invariant on the left under open compact subgroups $J_p$.
   So $f$ is left invariant under an open compact subgroup $K_f$ of $G(\mathbb A_f)$, and every
   vector of a translate space is $K_f$-fixed.
2. *Finitely many summands.* There are finitely many irreducible $(\mathfrak g,K_\infty)$-modules
   with infinitesimal character $\nu$, so some finite set of $K_\infty$-types contains a type of
   each of them. For each type in this set, Harish-Chandra's finiteness theorem bounds the dimension of the $K_f$-fixed
   automorphic forms of that type with infinitesimal character $\nu$. Hence the irreducible
   summands of the discrete spectrum with infinitesimal character $\nu$ and nonzero $K_f$-fixed
   vectors are finite in number, counted with multiplicity, and each $K_\infty$-type $\tau$
   occurs in each of them at most $\dim\tau$ times.
3. *Truncation.* Let $a_n$ be the part of $f$ (on the left in the archimedean variable) of
   $K_\infty$-types $\tau$ with $|\tau|\le n$. The left $K_\infty$-translates of $a_n$ span a
   space with only these types, so the translate space of $a_n$ in $D$ lies in the $K_f$-fixed
   vectors of these $K_\infty$-types; by step 2 its dimension is bounded by a polynomial in $n$.
   Since $f_\infty$ is smooth with compact support, $\int|f-a_n|$ decreases faster than any power
   of $n+1$.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2
  (`moeglin-waldspurger-2016-twisted-stabilization-2`), Chapitre X: X.5.1 (printed p. 1206), the
  selected discrete term $\pi_{\mathrm{disc},\nu}(c^V)$; X.5.3, conditions (iv) and (v) of a
  semi-finite representation (printed pp. 1207–1208): at fixed infinitesimal character and for
  a finite set of $K$-types only finitely many components contribute, so $\pi^K_\nu$ has finite
  length.
- Harish-Chandra, *Automorphic Forms on Semisimple Lie Groups*, notes by J. G. M. Mars, Lecture
  Notes in Mathematics 62, Springer, 1968, Chapter I, §2: the finiteness theorem. The Library
  states it for connected reductive groups over number fields as
  `Langlands.Automorphic.GroupSchemeFunctions.ParabolicHarishChandraFinitenessStatement`
  (module `Langlands.Automorphic.GroupSchemeHarishChandraFinitenessStatement`).

The statement is formulated for the translate estimate of `SelectedTrace` rather than for
$K_\infty$-finite tests as in X.5.3 of the source; the truncation in step 3 connects the two.
