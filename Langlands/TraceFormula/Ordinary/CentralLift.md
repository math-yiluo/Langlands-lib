# Central projection of norm-one tests and their integrated actions

Arthur, *A stable trace formula I. General expansions*, §2, pp. 24–25 and §3,
pp. 39–40 (`arthur-stable-trace-formula-I`), projects a test on $G(\mathbb A)^1$
to a central-character test on $G(\mathbb A)^Z$. On the norm-one group this
uses the fibre $Z(\mathbb A)^1$. The corresponding projection of a distribution
uses the different space $Z(F)\backslash Z(\mathbb A)^1$.

## Test projection

Write $H$ for the norm-one group and $Z$ for the image of $Z(\mathbb A)^1$
in it. The results apply to any topological group $H$ and central subgroup $Z$
with the indicated measure hypotheses. For $f\in C_c(H,\mathbb C)$,
`translate` is $f_z(x)=f(zx)$ and `project` is
$$P_\zeta f(x)=\int_Z f(zx)\zeta(z)\,dz.$$
Right invariance of $dz$ gives `project_mul`, the transformation law with
$\zeta^{-1}$. This identity uses the total integral. The application to
continuous characters of closed subgroups with Haar measure has compactly
supported continuous integrands on each fibre.

## Integrated action

Let $H$ be second countable with a Borel measure $dx$ finite on compact sets.
Let $\rho$ be a strongly continuous isometric representation on a complex
Hilbert space and $W$ a complete submodule on which $Z$ acts by $\zeta$.
`action` compresses `TwistedDiscrete.integratedOperator` to $W$. When $dx$
is left invariant, the substitution $x\mapsto zx$ and centrality give
$$\rho(f_z)|_{W,\mathrm{compressed}}=\zeta(z)^{-1}\rho(f)|_{W,\mathrm{compressed}}.$$
`action_translate` proves this at the operator level. `trace_translate`
deduces the corresponding trace identity under the trace-class hypothesis
on the original compression and proves trace class for the translated one.

Suppose $d\dot x$ on $Z\backslash H$ satisfies `IsCompatible` with $dx,dz$.
For $v\in W$ and arbitrary ambient $u$, `inner_integrated` proves
$$\langle u,\rho(f)v\rangle=
\int_{Z\backslash H} P_\zeta f(x)\langle u,\rho(x)v\rangle\,d\dot x.$$
Indeed $f(x)\langle u,\rho(x)v\rangle$ is continuous and compactly supported.
Its actual quotient average is the displayed integrand, evaluated in Lean
at `q.out` for each coset `q`. The identification proves integrability
without requiring a measurable section. Testing against every $u$ gives
`action_eq_of_project_eq` for any two lifts with equal projection. In
particular their compressed traces agree. The result does not require $W$
to be irreducible or invariant under all of $H$.

This argument concerns the restriction of the projected test to $H$.
Existence of Hecke lifts on the whole height-constrained group, the
automorphic realizations of the representations and trace-class bounds
for those actions are separate questions.
