# The integral kernel on the image torus

Work in the resolution of an `EndoscopicTorus` in a `QuasiSplitChart`.
Admissibility means that the chosen maximal torus \(T\) belongs to a
geometric Borel pair preserved by the twist \(\theta\).
Let \(i:V\to T\) include the image torus of \(1-\theta\), let
\(v:T\to V\) be the quotient map, and let \(r:T_{\rm sc}\to T\)
be the map in the simply connected resolution. Write \(p\) for the
projection from the geometric cocharacters of \(T\) to the algebraic
fundamental group. Over a number field, if the twist on cocharacters
has finite order, `imageProjection_eq_zero_iff` gives
\[
  \ker(-p\circ i_*)=\operatorname{im}(v_*\circ r_*).
\]

## Proof

`twistSum` is the sum of the powers of the twist from zero to \(n-1\).
For \(\theta^n=1\), shifting the summation by one leaves this map
unchanged. By the perfect pairing, composing any character with the
sum on cocharacters gives another character. This character is
invariant and therefore kills \(V\) by `image_comp_eq_zero`.
The other side of perfectness gives `image_twist_sum_zero` on all
cocharacters of \(V\).

For a cocharacter \(x\) in the kernel, \(i_*x\) belongs to the integral
coroot lattice. Choose a positive period of the twist. The preserved
Borel pair gives a positive system on this torus, so the twist permutes
the basis of simple coroots. This is the integral permutation action
needed by `Twist.coroot_difference`. Applying it to the vanishing
sum gives \(i_*x=y-\theta y\) with \(y\)
in that same lattice. By `projection_eq_zero_iff`, \(y=r_*u\) for some
\(u\). The identity \(i_*v_*=1-\theta\) and injectivity of \(i_*\)
now give \(x=v_*r_*u\). Conversely the twist descends through \(p\)
by `centrePull_projection`, so \(p(1-\theta)r_*=0\).

This calculation derives the exactness needed in the relative
presentation from the geometric resolution and the coroot action.
It does not require \(v_*\) to be surjective on integral cocharacters.
