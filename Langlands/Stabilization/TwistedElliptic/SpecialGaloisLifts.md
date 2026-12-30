# Galois comparison on the two covers

This is a lifting calculation for the test maps of `SpecialTestMaps`.
Put $f=i'(k_A)w$ and $d=f\sigma(f)^{-1}$. The test maps compare the two
Galois actions on the common ambient group by conjugation by $d$.

For `stable_galois`, suppose the image of $d$ in the target enlargement
is the product of a stable cover image and a geometric stable torus
point, up to an element centralizing the stable subgroup. Lift the torus
point geometrically modulo that centralizer by specializing the local
lift. The remaining ratio commutes with the first cover image, so the
product of the two lifts still gives the prescribed conjugation. Apply
`TestIso.Conjugates.lift` to the square from the stable cover to the
ambient group, using semisimplicity and the central kernel. The resulting
conjugation on geometric adelic points is the torus action followed by
inner conjugation by the first lift.

For `ambient_galois`, `Diagonal.ambient_inner` supplies an inner lift of
the image of $d$ modulo the center. Applying the same comparison to the
ambient cover gives the action of that image on the target cover.
