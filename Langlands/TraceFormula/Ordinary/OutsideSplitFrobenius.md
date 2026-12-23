# Partial adjoint products for the split torus of SL₂

This is the Hecke character specialization of the outside Euler products
in Arthur, *A stable trace formula I. General expansions*, §3, (3.7)–(3.10).
It combines the spherical spectrum in `OutsideSplitSpectrum`, the actual
adjoint lines of `OutsideSplitDual` and the finite order theorem for partial
Hecke L-functions in `OutsideHeckeOrder`.

For an idele class character $\chi$ of a number field $K$, `ramified` is
the finite set of finite places at which the character is nontrivial on
integral units. With any finite set $V$ containing these places, `family`
uses the class with coordinate $t_v=\chi_v(\varpi_v)$ at $v\notin V$.
Here $\varpi_v$ has order one. `family_restrict` expresses compatibility
under enlarging $V$. The local eigenvalue on the class of $x$ is
$t_v^{\operatorname{ord}_v(x)}=\chi_v(x)$ by the conductor-zero identity
`HeckePoles.finiteComponent_eq_zpow`. Thus `eval_family` and `family_unique`
identify the family uniquely by its local characters.

For a nonzero real twist scale $k$, the weight `weight K k hk` uses the upper
line. Its inverse uses the lower line and scale $-k$. At each retained place,
`upper_line` and `lower_line` exhibit the same Frobenius lift on the two
one-dimensional spaces. Its scalars are $t_v$ and $t_v^{-1}$.
Consequently `upper_L` and `lower_L` identify the adjoint products with the
partial Hecke L-functions for $\chi$ and $\chi^{-1}$, respectively. For a
unitary character, `opposite` gives the conjugation relation of the two
local Euler blocks. `finiteOrder` and `finiteOrder_inverse` give the input
to `Satake.r` for either choice of line, with that weight repeated over the
specified index set. In a rank-one reference chamber the index set has one
member. These finite order results hold without unitarity.

The identification uses local spherical characters at every place outside
$V$. It does not construct an automorphic Hilbert space decomposition.
