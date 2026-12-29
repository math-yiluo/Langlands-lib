# The determinant and forms of the general linear group

Let \(n\) be a nonempty finite index type with decidable equality. For a
connected reductive group \(G\) over a number field \(F\) equipped with an
isomorphism \(G_{\bar F}\simeq\mathrm{GL}_{n,\bar F}\),
`shaOrder_of_generalLinearForm` proves

\[
  |\mathrm{ShaOne}(G)|=|\mathrm{DualCentreSha}(G)|
  \quad\text{and}\quad
  \mathrm{NumberFieldHasseKernel}(F,G)=\{1\}.
\]

The first equality uses `Nat.card`. The second assertion is expressed by
`Subsingleton` on the pointed kernel. `shaOrder_generalLinear` gives the
order equality directly for the split matrix group.

## Determinant coordinates

Over any field `determinant_fppf` identifies the determinant as an fppf
quotient by the full special linear subgroup. The coordinate diagonal map
at one index is a section by `characterRestrict_coordinate_determinant`,
so the determinant is surjective. Flatness follows from
`GroupScheme.flat_of_surjective` with smooth target. The finite
presentation condition follows by composition with the base map, and
`SpecialLinear.range_inclusion_eq_range_kernelι` identifies the kernel.

Over the number field the special linear inclusion exhibits the derived
group, which is simply connected. `Endoscopy.LocalDuality.cocenterClasses`
therefore makes the determinant an isomorphism on fundamental groups.
`determinantFundamental` inverts `torusToFundamental` on the target,
identifies the scalar extension of \(\mathbb G_m\) with \(\mathbb G_m\),
and uses `gmEndEquiv` to read every cocharacter as its integral exponent.

This calculation supplies the integral coordinates required by
`shaOrder_of_geometricLine`. Composing the given geometric isomorphism
with the inverse of `GeneralLinear.baseChangeIso` supplies the other
comparison. The determinant itself is used only on the split model.
