# Lifting a finitely generated group through the exponential

If the only element of finite order in a finitely generated subgroup
of the nonzero complex numbers is the identity, then taking a positive
power is injective on that subgroup. Its additive form is thus a
torsion-free finitely generated module over the integers and has a
basis. `integral_basis` records the resulting lattice coordinates.
Choose the complex logarithm separately on the basis and
extend by integer linearity. Induction on the span proves that
exponentiating the extension recovers the original group element.
This gives the logarithms required by `MatrixInterpolation.mem_neutral`.
