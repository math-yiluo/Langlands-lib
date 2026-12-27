# Continuity of the relative Weil cocycle

Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §7.1, use
continuous Weil cocycles in the equivalence of pairs. This module
derives continuity of the restricted lift difference in the matrix
model of §2.1. The hypotheses on \(W\) are that it is a topological
group and a Baire space. The matching problem is the one in
`MarkedCompatibility`, arising in comparison with Labesse, *Stable
twisted trace formula: elliptic terms*, §IV.3.

Fix the alignment \(x\) and write \(j\) for the target full torus
embedding. The set `liftSpace` consists of all triples \((w,g,h)\)
with the following properties.

* The two matrices belong to the respective extensions over \(w\).
* The target lift \(h\) acts on \(j\) by the prescribed Galois action.
* The matrix \(xgx^{-1}h^{-1}\) belongs to the image of \(j\).

`closed_liftSpace` proves this set is closed. The ambient dual group
is the kernel in a closed Galois model. The endoscopic extensions are
closed by their continuous splittings and the closedness of the
connected centralizers. The Galois action on the torus lattice is
locally constant. The image of \(j\) is closed by the centralizer
condition on the ambient marking.

The proof of `continuous_restriction` proceeds in three steps.

1. On `liftSpace`, the relative matrix varies continuously. Faithfulness
   of the diagonalized torus embedding implies that the diagonal weights
   generate its lattice. Thus evaluation at any lattice element is
   continuous, by closure under multiplication and inversion starting
   with the diagonal entries. By `restrict_unique`, the coordinates
   on \(\widehat V\) depend only on \(w\).
2. A choice of representatives at every \(w\) ensures that the projection
   of `liftSpace` is surjective. Cover the pair of matrix groups by
   countably many compact sets. The projections restricted to these sets
   are closed maps. By Baire one of the images has nonempty interior.
   At a point of that interior continuity of the entire family of
   coordinates follows by projecting the closed inverse image of the
   complement of any open neighborhood.
3. Left translation and the cocycle equation transport continuity at
   this one point to every point. Each fixed translating element acts
   on a coordinate by changing its lattice argument.

`continuous_relative_cycle` now proves the full continuous cocycle
condition for the relative pair, with no regularity required of the
chosen representatives. The result concerns differences at an alignment
with the stated ambient marking. It does not assert arithmetic duality.
