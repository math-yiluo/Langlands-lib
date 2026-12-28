# Finite type models for adelic lifting

The theorem `Adelic.exists_smooth_model` concerns a smooth algebra \(D\) over a
commutative ring \(A\) such that \(\operatorname{Spec}D\to\operatorname{Spec}A\)
has geometrically connected fibres. Here geometric connectedness includes
nonemptiness. The theorem constructs finitely generated intermediate rings
\(R\subseteq T\subseteq A\) over the integers, an \(R\)-algebra \(B\), and
an \(A\)-algebra isomorphism
\[
D\simeq A\otimes_R B.
\]
There is a real constant \(C\) with the following property. Suppose \(V\) is a
Henselian local ring and \(V\to K\) is a surjective algebra map to a finite
field with \(\#K>C^2\). For every ring homomorphism \(p:T\to V\) there is a
ring homomorphism \(q:B\to V\) agreeing with \(p\) on \(R\).

This formulation separates the ring of definition of the equations from the
larger ring on which one can control their fibres. It is derived from smooth
Noetherian descent and uniform Lang–Weil lifting for the local solubility
argument in `CriterionAdelicLifting`. In that application \(A\) is the adele
ring and almost every finite projection of \(T\) has integral image.

## Proof

1. `Algebra.Smooth.exists_subalgebra_fg` gives \(R,B\) and the indicated
   isomorphism with \(B\) smooth over \(R\). The tensor product square of
   spectra is cartesian. `connected_preimage` uses this square, the isomorphism,
   and `geometricallyConnectedFiberLocus_baseChange` to show that the inverse
   image of the geometrically connected fibre locus in \(\operatorname{Spec} A\)
   is the whole space.
2. `exists_fg_preimage_univ` proves this last property descends to a finitely
   generated intermediate \(R\)-algebra for any constructible locus. Write
   \(\operatorname{Spec} A\) as the inverse limit of the spectra of the
   finitely generated \(R\)-subalgebras of \(A\). Pull the constructible set
   back to one stage. The stage is affine and the structure morphism is
   quasi-compact, so the pullback is constructible. Apply
   `exists_map_preimage_eq_univ_of_isConstructible` to obtain fullness at a
   further stage.
3. `exists_fg_connected` applies this argument to the constructible locus
   supplied by `geometricallyConnectedFiberLocalConstructibility`. Thus the
   base change to some \(T\) has geometrically connected fibres. Finite type
   over the integers follows by transitivity.
4. `finiteType_base` passes to the structural map to the spectrum of the
   universe lift of the integers. `exists_lift_bound` applies the Henselian
   part of `uniformLangWeilComponentLifting` with `uniformLangWeil` to the
   pullback family over \(T\). Its smoothness comes from base change, and its
   affineness supplies quasi-compactness and separatedness. The resulting
   lift composed with the projection to \(\operatorname{Spec} B\) gives \(q\).
   The pullback square gives the agreement on \(R\).
