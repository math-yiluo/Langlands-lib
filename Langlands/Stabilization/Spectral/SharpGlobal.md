# Automorphic sharp characters at a fixed level

`SharpGlobalStatement` formalizes the remark of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, X.6.3, p. 1223 and
the uniqueness used on p. 1225.

For a number field and an `AdelicTwist` the group `Sharp.Adeles` is the
restricted product of the sharp groups of the actual local twists,
with respect to the prescribed subgroups. `Sharp.GlobalAction` supplies
the local actions with their finite quotients, local topologies,
distinguished open subgroups (compact at finite places), the rational
diagonal and the adelic map from \(G\). The last map is required to be
the rational map to the sharp group in each local coordinate and to
commute with the diagonal. `Sharp.omega` restricts the fixed character
of \(G(\mathbb A_F)\) by the single-place inclusion.

`GlobalAction.C V` consists of complex multiplicative characters of
the restricted product that extend the fixed character, are trivial
on rational sharp points and on the outside compact, and are continuous
in each local component. Triviality on the whole outside compact makes
this the usual continuity condition. On the open subgroup integral off
\(V\), only the finitely many displayed components enter the product.
The level here is a finite set of all kinds of places. For X.6.3 it
includes the infinite and ramified places, and the subgroup at each
infinite place can be taken to be the full group.

`Large U` is (1) of X.6.3. After left multiplication by the inverse of
a rational sharp point, the adelic element is integral off \(U\).
The statement assumes this factorization at some \(U\supseteq V\).
It gives monotonicity in \(U\), local finiteness of the possible
extensions, the local restriction and unramified conditions, and
injectivity of restriction to \(U\) on \(\mathcal C(V)\). In particular
\(\mathcal C(V)\) is finite even when \(V\) itself is smaller.
