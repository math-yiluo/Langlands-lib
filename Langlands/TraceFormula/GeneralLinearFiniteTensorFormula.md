# The finite tensor formula on full adelic points of GL_n

`GeneralLinearFiniteTensorFormulaStatement` expresses the finite
Schwartz tensor, evaluated on the finite part of a full adelic
group-scheme point, in terms of its local coordinates. A local function
at each chosen place is the pullback of the corresponding matrix
test by `localGLHomeomorph`. The value is their finite product if the
remaining finite coordinates are all integral and zero otherwise.
There is no archimedean factor in this formula.

The proof uses `finiteHomeomorph_finite` and
`finiteComponent_adelicHomeomorph` to identify each local matrix
component. The same identifications equate membership of the away
component in the integral subgroup with the condition on all outside
local coordinates. Applying `finiteSchwartzTest_apply` then gives the
formula by the two cases of the away indicator. This supplies the
finite-coordinate tensor identity used when the archimedean factors
are varied independently.
