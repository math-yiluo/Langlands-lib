# Central test data from an algebraic torus

Let \(j:T\hookrightarrow G\) be a closed central torus over a number field.
Take test compacts, a continuous circle-valued character \(\zeta\) of
\(T(\mathbb A)\), and Haar measure \(dz\) on \(T(\mathbb A)^1\).
`CentralTorus.datum` makes the adelic image the central subgroup for
ordinary tests. It works in particular for an induced central torus.

`imageEquiv` is the topological group isomorphism onto the image of \(j\)
on adelic points. `kernelEquiv` similarly identifies the norm-one torus
with the ambient height kernel in the image. The proof uses the closed
embedding on adelic points for continuity of the inverses and
`toKernel_surjective` for surjectivity on the kernel.

The character is transported along the first isomorphism and \(dz\) along
the second. `datum_character`, `datum_onKernel` and `datum_measure` record
the normalizations. The transported Haar measure is right invariant by
centrality. `datum_compact` supplies compactness for the principal quotient
and `automorphic` uses `principal_iff` to show that triviality on \(T(F)\)
suffices for the character average.

For \(x\) in the height domain and any \(a\in T(\mathbb A)\) with
\(j(a)x\in G(\mathbb A)^1\), `project` gives the value of the projection
of a norm-one test \(g\) as
\[
   \int_{T(\mathbb A)^1} g\bigl(j(z)j(a)x\bigr)\,\zeta(za)\,dz.
\]
This follows from `CentralFibre.project_integral` by changing variables
along `kernelEquiv`. In particular there is no change of Haar scalar.

`level` takes a finite place set and a compact open outside subgroup
on whose adelic preimage \(\zeta\) is trivial. The required splitting of
the central subgroup across places follows from `ofPlaces_atPlaces_mem_map`.
