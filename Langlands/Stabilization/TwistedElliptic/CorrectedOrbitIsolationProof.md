# Orbit isolation by invariant coordinates

`correctedOrbitIsolation` proves `CorrectedOrbitIsolationStatement`. The common argument extends the isolation method of `SpecialIsolation` to endpoints represented only locally in the fppf topology. It applies to two inner forms with the same geometric chart even when the two twists differ.

## Comparing the endpoints

A local representative of a coset gives a twisted conjugator after pulling the cover back to the geometric adele ring. The affine refinement of this cover gives an injective extension of that ring by faithful flatness. Evaluate any invariant regular function on the chart over this extension. Twisted conjugation leaves its value unchanged, and injectivity descends the equality. Thus `Kappa.invariant_endpoint` identifies the value at the adelic endpoint with the constant tensor obtained from the geometric image of its rational origin.

`Kappa.isolate_chart` uses the finite family from `twistedOrbitSeparation`. For each function in the family, `isolate_constant` gives a neighbourhood of the specified adelic point where the only possible constant tensor value is the value at that point. Intersecting these finitely many neighbourhoods forces equality of all the separating coordinates whenever an endpoint from the other chart has the same image. Both geometric origins satisfy the preservation hypothesis of orbit separation, so a geometric conjugator exists.

## The two applications

At the unitary identity, `correctedUnitaryDetection` supplies a detected trial with nonvanishing signed integral inside this neighbourhood. Pulling a geometric conjugator back through the inner form gives a transporter from the identity. Its Galois coboundaries stabilize the identity since both endpoints are rational. The equality of the stable and full geometric centralizers at the identity makes this stable conjugacy.

On the central form, each datum identifies the identity in its own twisted chart with the specified rational point. Comparing the charts at two such points changes the avoidance question into geometric conjugacy in the common group, whose chart twist is the identity. Hence the neighbourhood excludes every geometric class other than the specified one.
