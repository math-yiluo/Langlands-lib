# Additivity of the graph index and the comparison cochain

These identities supply the scalar part of the direct sum construction in Fintzen–Kaletha, arXiv:2611.31396v1, Lemma A.8.9, p. 94. They follow from the Witt group law, the Maslov formula of Appendix A.2, the graph index of Appendix A.3 and the quadrilateral of Lemma A.8.6(1). The proofs work for finite families of finite-dimensional spaces over any field with two invertible.

`classOf_pi` proves the Witt class formula for the sum of quadratic forms on a dependent product. During finite set induction, keep the whole product as ambient space and sum only the terms indexed by the chosen subset. For a new index \(i\), the map from \(V_i\times\prod_j V_j\) which replaces the \(i\)-th coordinate by the first argument is surjective. Pulling the enlarged form back gives the binary orthogonal sum of \(q_i\) with the previous form. Now `classOf_comp` and `classOf_prod` apply even if some coordinates are radical. The empty sum uses `classOf_zero`.

To prove `maslov_pi`, regroup triples of product vectors into families of triples. This gives a surjection under which the sum of the component cyclic forms pulls back to the cyclic form on the product. The class formula therefore applies without any Lagrangian hypothesis.

`doubleComponents` pairs the two vectors at each index. The sign in \((-\eta)\oplus\eta\) distributes over the sum. The images of block diagonal graphs and products of subspaces are the corresponding products of images. Applying `maslov_map` and `maslov_pi` gives `graphIndex_pi`. For `graphComparison_pi` first split the quadrilateral into two triangles and use `pi_translate` on the translated product subspace.
