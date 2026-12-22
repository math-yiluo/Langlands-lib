# Quasi-semisimple parts along the rational unipotent radical

Module `Langlands.TraceFormula.GeometricKernel.RadicalSemisimple`. It states
`Langlands.TraceFormula.GeometricKernel.RadicalSemisimpleConjugacyStatement` and
does not prove it.

## Statement

The statement assumes `JordanStatement` (module
`Langlands.TraceFormula.GeometricKernel.Jordan`). Its setting is that of
`Adelic.ClassStabilityStatement` (module
`Langlands.TraceFormula.GeometricKernel.ClassStability`):

- $F$ is a number field and $G$ a connected reductive group over $F$, affine and
  locally of finite type;
- $i : T\to G$ is a maximal split torus (a monomorphism) and $\nu$ a generic
  cocharacter of $T$;
- $\theta$ is an automorphism of $G$ preserving the minimal standard parabolic
  and its standard Levi (`FixesPair`);
- $b$ is a `BasedAction` of $\theta$ that satisfies `BasedAction.Transports`;
- $J$ = `roots b.perm I` is the union of a set $I$ of orbits of $b$ on the
  simple relative roots.

Write $P$ for the standard parabolic `standardParabolic i ν J` and $N$ for its
unipotent radical `standardUnipotent i ν J`. Their rational points
`standardParabolicPoints i ν J` and `standardUnipotentPoints i ν J` are subgroups
of $G(F)$. Write $\theta(r)$ for `rationalPoints.mapEquiv θ r`.

Recall that `IsSemisimplePart θ d s` (module
`Langlands.TraceFormula.GeometricKernel.Classes`) means:

- $s$ is quasi-semisimple for $\theta$, i.e. `TwistedSemisimple θ s`:
  $\operatorname{Int}(s)\circ\theta$ preserves a Borel pair of $G$ over the
  algebraic closure of $F$;
- $d=us=s\theta(u)$ for a rational point $u$ that is unipotent in every algebraic
  matrix representation.

In left coordinates $d\delta_0=u\,(s\delta_0)=(s\delta_0)\,u$ in the twisted space.

**Statement.** Let $d\in P(F)$, $n\in N(F)$ and $s,t\in G(F)$ with
`IsSemisimplePart θ d s` and `IsSemisimplePart θ (d * n) t`. Then there is
$r\in N(F)$ with
$$
t=r^{-1}\,s\,\theta(r).
$$
So the quasi-semisimple part of $(d\delta_0)\,n$ is conjugate to that of
$d\delta_0$ by an element of the rational radical.

The hypothesis `JordanStatement` gives the existence and uniqueness of
quasi-semisimple parts. The conclusion is about given parts $s$ and $t$, so the
statement does not depend on the existence part. The hypotheses
`FixesPair` and `BasedAction.Transports`, with $J$ a union of orbits, make
$\theta$ preserve $P$, its standard Levi $M$ and $N$; the module
`Langlands.TraceFormula.GeometricKernel.StructureProof` derives
$N=\theta^{*}N$ from them (`image_roots`).

## Source and derivation

Source: Labesse–Waldspurger, *La formule des traces tordue d'après le Friday
Morning Seminar*, `labesse-waldspurger-2012-friday-morning-seminar`, folder
SHA-256 `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`, file
`1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`:

- lines 4465–4474 (chapter 1): quasi-semisimple elements as those whose adjoint
  action preserves a Borel pair, and the Jordan decomposition
  $\delta=s_\delta n_\delta=n_\delta s_\delta$ in $\widetilde G(F)$;
- lines 9952–10008 (chapter 9, section *Développement géométrique grossier*),
  the lemma labelled `surjnil` and its proof. For $\delta\in\widetilde P$, put
  $\theta_\delta=\operatorname{Ad}(\delta)$ and let $N(\delta)$ be the subgroup
  of $N$ centralizing the semisimple part $\delta_s$. The lemma says that the map
  $N\times N(\delta)\to N$, $(n,n')\mapsto n^{-1}n'\theta_\delta(n)$, is
  surjective. The proof uses a $\theta_\delta$-stable filtration of $N$ by normal
  subgroups. The unipotent part of $\theta_\delta$ acts trivially on its
  successive quotients. On the vector group quotients of the sets
  $N_kN(\delta)$, $\theta_\delta$ acts by a semisimple endomorphism without
  eigenvalue $1$.

The statement is not written in this form in the source. It follows from the
lemma as follows. Let $\delta=d\delta_0$, $\delta_s=s\delta_0$, and let
$n\in N(F)$. The lemma, applied over $F$ (the filtration and the semisimple
actions are defined over $F$, which has characteristic zero), writes
$n=k^{-1}n'\theta_\delta(k)$ with $k\in N(F)$ and $n'\in N(\delta)(F)$. Then
$$
\delta n=m^{-1}(\delta n')m,\qquad m=\theta_\delta(k)\in N(F).
$$
The element $n'$ commutes with $\delta_s$, so $\delta n'=(n_\delta n')\delta_s$.
Here $n_\delta n'$ is unipotent and commutes with $\delta_s$. By uniqueness of
the Jordan decomposition, $\delta_s$ is the quasi-semisimple part of
$\delta n'$. Conjugating by $m$, the quasi-semisimple part of $\delta n$ is
$m^{-1}\delta_s m$. In left coordinates this is $t=r^{-1}s\theta(r)$ with
$r=m\in N(F)$.

The argument uses that $\delta_s$ lies in $\widetilde P(F)$, so that
$\operatorname{Ad}(\delta_s)$ preserves $N$. This is the compatibility of the
Jordan decomposition with the parabolic $\widetilde P$ used in the source.

The same assertion holds over any field of characteristic zero. It is stated
over number fields, in the setting of `Adelic.ClassStabilityStatement`, because
`JordanStatement` is.

## Use

The module `Langlands.TraceFormula.GeometricKernel.ClassStabilityReduction`
proves `Adelic.classStability_of_radicalSemisimpleConjugacy`: this statement
implies `Adelic.ClassStabilityStatement`.
