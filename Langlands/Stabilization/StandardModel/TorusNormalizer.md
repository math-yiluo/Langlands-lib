# Finiteness of normalizer classes from a centralizer bound

For a torus \(T\) in a complex algebraic matrix group \(G\), the
normalizer in \(G\) is algebraic. To test it, substitute the entries
of each conjugate of each torus point into the equations of \(T\),
using both directions of conjugation. These substitutions are
polynomial in the matrix and inverse entries.

The connected normalizer centralizes \(T\). Indeed the orbit of a
fixed point of \(T\) is countable, since every normalizing element
acts through an integral change of the character lattice. The
orbit under the identity component is preconnected and hence a
singleton by total disconnectedness of countable subsets.

Suppose the identity component of the centralizer in \(G\) is
contained in \(T\). The identity component of the normalizer is
then also contained in \(T\). Inverses of representatives of distinct
normalizer classes modulo \(T\) are separated by components, so
`FiniteComponents.separated` gives finiteness. When \(T\) is in
the identity component of \(G\), `NormalizerEnumeration.exists_fibre`
supplies a full Weyl enumeration.
