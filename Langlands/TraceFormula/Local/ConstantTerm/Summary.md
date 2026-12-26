# The normalized local constant term: the combined statement

`NormalizedConstantTermStatement` is the conjunction of the statements on the normalized constant
term `f ↦ f_{M,ω}` of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
§I.3.1, pp. 56–57, made in five modules:

- `ConstantTermStatement` (module `Langlands.TraceFormula.Local.ConstantTerm.Basic`): convergence,
  continuity and compact support for continuous compactly supported tests, the change of Haar
  measures, the modulus, the character factor, the regular orbital identity and the comparison
  of two charts with the same Levi space (possibly different `K` and parabolic). The orbital
  identity and the comparison both assume integrability of the ambient `weightedOrbit` for the
  chosen quotient measure. This function is zero by definition if `ω` is nontrivial on `H`.
  The two constant terms have equal orbital integrals wherever both charts satisfy the hypotheses
  of the orbital identity with matching factors. Independence on the whole invariant
  quotient also needs these data on the regular locus and the separation of Levi classes by
  orbital integrals there, which the statement does not include (see the page of `Basic`);
- `ConstantTermParabolicStatement` and `ConstantTermSchwartzStatement` (module `Parabolic`): the
  comparison with `SimultaneousTransfer.ParabolicChart.constant` and the linear map of
  Schwartz–Bruhat spaces, for a locally constant modulus;
- `ConstantTermSmoothnessStatement` (module `Smooth`): over real Lie groups, smoothness of the
  constant term of smooth compactly supported functions, a support bound uniform in the support
  of `f`, and seminorm estimates; together they express continuity for the inductive limit
  topology of `C_c^∞`, stated through seminorms rather than through a topology on the function
  spaces;
- `AuxiliaryStatement` (module `Auxiliary`): the central character, continuity, and support
  compact modulo the center (a compact set of `Y₁` meets the `Z`-orbit of every point of the
  support) of the auxiliary constant term on a central extension whose Levi space `Y₁` maps onto
  `Y` with the `Z`-orbits as fibres, and its comparison with
  `SimultaneousTransfer.AuxiliaryLevi.constant`;
- `GLTwo.GLTwoStatement` (module `GLTwo`): the explicit check for split `GL₂` with its diagonal
  Levi subgroup, with the existence of an Iwasawa chart asserted over nondiscrete fields.

The untwisted case is the chart `IwasawaChart.ordinaryChart` of the module `Ordinary`, to which
the statements about an arbitrary twisted Levi chart apply. The module states the conjunction and does not prove it.
