# Finite covolume along a closed normal inclusion

Let \(j:H\to G\) be a closed embedding of topological groups, with closed
normal image \(L\) and compact left quotient \(L\backslash G\). The groups
are locally compact and second countable with Borel measurable spaces, and
\(G\) is Hausdorff. Suppose \(\Lambda\subset H\) and \(\Gamma\subset G\)
are discrete subgroups with \(j(\Lambda)\subseteq\Gamma\).
`isFiniteMeasure_haarQuotientMeasure_of_cocompact_embedding` passes finite
Haar covolume from \(\Lambda\) to \(\Gamma\). This is a consequence of
Weil integration and the modular character formula for a closed normal
subgroup. It allows one to pass from a connected group to a group with
compact quotient on adelic points of norm one.

## Haar invariance

A lattice in \(H\) implies right invariance of its left Haar measure by
`isMulRightInvariant_haar_of_isFiniteMeasure`. Identify \(H\) with \(L\)
by the closed embedding. The restriction of the modular character of \(G\)
to \(L\) is trivial by `modularCharacter_subgroupEquiv`, since \(L\) is
normal. Thus the character descends to a continuous function on the compact
quotient. If it takes its maximum at the coset of \(g\), the inequality
\(\Delta(gx)\leq\Delta(g)\) gives \(\Delta(x)\leq 1\) for all \(x\).
Applying the same bound to \(x^{-1}\) gives equality, proving right
invariance on \(G\).

## Bounding the fibers

Choose the Borel fundamental domains \(D\) of \(\Gamma\) and \(E\) of
\(\Lambda\) given by `LeftCosetSpace.fundamentalDomain`. For fixed \(g\),
the set of \(h\) with \(j(h)g\in D\) has Haar measure at most that of
\(E\). Otherwise `IsFundamentalDomain.exists_ne_one_smul_eq` gives two
points there related by a nonidentity element of \(\Lambda\). Uniqueness
of the translating element for \(D\) and injectivity of \(j\) exclude this.

Transport Haar measure on \(H\) to \(L\) and use `compatibleMeasureExists`
to obtain a regular measure on \(L\backslash G\). The nonnegative Weil
formula for the indicator of \(D\) integrates the preceding fiber measures
over the quotient. Its mass is finite by compactness, so the uniform bound
by the finite volume of \(E\) proves finiteness of the volume of \(D\).
This volume equals the total Haar quotient measure in the conclusion.
