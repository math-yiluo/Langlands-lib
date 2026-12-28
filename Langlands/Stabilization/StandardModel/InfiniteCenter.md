# Vanishing for an infinite centre

This is the connected infinite-centre step of Arthur, *Unipotent
Automorphic Representations: Global Motivation*, §8, pp. 55–56,
Remark 2 and the proof of Lemma 8.2. `InfiniteCenter.vanish` uses
`TorusConjugacy` and `EnumerationInput` for the algebraic groups
occurring in the proof. The exclusion of elliptic elements in
`not_elliptic` needs only the Weyl part of the enumeration hypothesis.

The centre is algebraic because commutation is a system of matrix
equations. It is reductive since each of its subgroups is normal in
the full group. For an infinite reductive group, conjugacy and a
finite Weyl enumeration supply a finite set of labels meeting every
component. Infinitely many elements share a label, and taking ratios
against a fixed element injects this fibre into the identity component.
Applying this to the centre shows that its identity component is infinite.
For connected $G$ this component lies in the centre of the connected
centralizer of every element. Consequently the elliptic transversal
is empty.

For the Weyl side, all central elements normalize the enumerated
torus. Infinitely many occupy one right coset, so their ratios give
infinitely many fixed points in the torus for each Weyl representative.
If $M=w-1$ had nonzero determinant, the fixed-point equations evaluated
on the columns of the adjugate would make every coordinate a root of
unity of order dividing $|\det M|$. These coordinates range over a
finite set, a contradiction. The Weyl sum thus has no regular terms.
