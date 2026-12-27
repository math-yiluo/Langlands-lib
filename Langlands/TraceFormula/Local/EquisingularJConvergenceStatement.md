# An ordinary orbital measure criterion for all equisingular laws

`EquisingularJConvergenceStatement` is an equivalence of two universal
propositions. Both concern connected reductive groups $G$ over nonarchimedean
local fields $F$ of characteristic zero. They use the rational point topology
of the affine group, Haar measures and the left quotient convention of
`OrbitMeasure`.

* `EquisingularJLawsStatement` requires integrability of the density,
  complex linearity, the uniform test function norm bound for each compact
  support, Haar scaling and vanishing under the full Levi centralizer
  obstruction. It allows all the specified parabolic height data and
  continuous complex characters.
* The other proposition only involves ordinary orbital measure. Take an
  automorphism $\theta$ of finite geometric outer order and a twisted point
  $p=zs$ in the rational chart. Here $s$ has a `SemisimpleModel` and $z$
  lies in the image of the rational points of the identity component of its
  twisted centralizer. Unipotence of $z$ means that $\rho(z)-1$ is nilpotent
  in every finite-dimensional algebraic matrix representation of $G$.
  Take a `PointCentralizer` for $p$ and let $H$ be the image of the rational
  points of its identity component. For every Haar measure on $G(F)$, every
  `OrbitMeasure` with compatible quotient measure $\nu$ on $H\backslash G(F)$,
  and every compact $S\subseteq G(F)$, require

  $$
      \nu\{Hx:x^{-1}p\theta(x)\in S\}<\infty.
  $$

No choice of Levi, parabolic heights, character or discriminant occurs in
this finiteness condition. The equivalence holds separately for each choice
of universe levels for the field, the parabolic index type and the height
space. It does not assert either universal proposition in isolation.

## Origin

This is an internal reduction for the first case of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), II.1.1–2,
printed pp. 184–186. The source gives the integral with unitary character
and invariant volume. The analytic laws here allow a continuous character
and the explicit additive Haar measure on the height space. Compact bounds
on the character modulus and the hull volume explain sufficiency. Necessity
uses the whole group as its own Levi with the trivial character and a
zero-dimensional height space of mass one. This argument uses integrability
of the density before multiplication by the discriminant.
