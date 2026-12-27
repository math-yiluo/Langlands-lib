# The covering torus and the kernel of the comparison

Consider tori \(U\xrightarrow{i}S\xrightarrow{f}T\) over a number field.
`CoversKernel i f` requires that \(f_*i_*=0\) on geometric cocharacters
and that for every absolute Galois invariant \(s\in\ker f_*\), some
positive multiple of \(s\) belongs to the image of \(i_*\). The lift of
this multiple may be arbitrary.

Assume this condition, a `LatticePresentation` for \(f\), and a map
of adelic complexes from `single U` to `pair f` whose degree \(-2\)
component is induced by \(i\). Then `toTorsion_eq_one_iff_cover` proves
that the kernel of the global torsion coordinate for \([S\to T]\) equals
the image of the induced map on classes. Its domain is the adelic
degree-two group of \(U\). This gives the covering image test used by
`RelativeCentre.DegreeOneSquare`.

## Proof

By `toTorsion_eq_one_iff`, any class with trivial coordinate is the
class of \((s,0)\) at a finite Galois level \(E\) splitting all three
tori, where \(s\) is invariant and \(f_*s=0\). Extend to geometric
cocharacters and lift a positive multiple of \(s\) by the hypothesis.
Since \(U\) splits over \(E\), the lift is defined at this level.
Summing its Galois translates gives an invariant lift \(u\) of \(ns\),
where \(n\) now includes the group order.

Use `larger_degree` to choose \(L\) with \([L:E]=nk\). Write \(j\) for
cocharacter extension. The image of the degree-two class of \(k j(u)\)
at the new level is the class of \(([L:E]j(s),0)\) by `cover_twoClass`.
This is the original class by `total_inflate`.

Conversely, use `twoClass_exhaust` on the degree-two class of \(U\) to
represent it at a common splitting level. The map of complexes acts by
postcomposition on the degree-two cochain and has trivial second
coordinate there. Its image is therefore a source class, which has
trivial torsion coordinate.
