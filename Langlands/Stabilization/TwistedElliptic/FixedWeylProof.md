# Weyl action of the neutral fixed group

`fixedWeyl` proves `FixedWeylStatement` for an endoscopic torus \(S\)
over a number field satisfying `S.Geometric`. Let \(H\) be the identity
component of the fixed group of the twist \(\theta\). Admissibility
supplies a preserved Borel pair whose torus has the same range as the
geometric torus of \(S\). By `WeylRestriction.neutral`, \(H\) is
connected reductive and contains the fixed cocharacters and geometric
fixed tangent vectors needed below.

The argument uses two regular cocharacters.

1. From the compatible pinning preserved by \(\theta\), descend the
   sum of the positive coroots by `WeylRestriction.positive`. Its lift
   to \(H\) is rational and its ambient geometric centralizer is the
   pinned torus. `WeylRestriction.quasiSplit` therefore gives a rational
   Borel of \(H\).
2. For the preserved pair of \(S\), use
   `QuasiSemisimpleFixed.exists_fixed_cocharacter` to obtain a geometric
   fixed cocharacter \(v\) whose centralizer is the given torus. Lift it
   to \(H\) and apply `WeylRestriction.intersection`. This gives a
   rational maximal torus of \(H\) with the required inverse image
   property on geometric points.

For a Weyl action represented by \(x\), `fixed_conjugate` shows that
\(xvx^{-1}\) also lifts to \(H\). Use the first cocharacter for the
strictly dominant reference chamber and the lifts of \(v\) and
\(xvx^{-1}\) as the two cocharacters in `pinnedNormalizer`. This gives
a geometric point \(y\) of \(H\) with \(j(y)^{-1}x\) in the original
torus, where \(j\) is the inclusion. By `replace_point`, \(j(y)\)
induces the required action on the quotient torus and intertwines the
twists in both directions.
