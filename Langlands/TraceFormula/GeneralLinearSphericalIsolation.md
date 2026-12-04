# Spherical isolation of a cuspidal canonical quotient summand

The spherical matrix chart identifies the canonical local action and the action used in the discrete-spectrum Hecke isolation statement. The Hecke character of a fixed line in a canonical cuspidal summand also acts on the spherical fixed vectors of the original cuspidal realization. The proof identifies the presented local component by isotypy, uses this equivalence to exhibit a nonzero fixed vector, and pulls the character back along the injective form-class map.

Two summands with equal spherical characters outside a finite set therefore satisfy the character hypothesis of `GeneralLinearDiscreteCuspidalHeckeIsolationStatement` when one of the summands is the canonical cuspidal closure. Applying that statement identifies the other summand with the same closure. This is the Hecke-class step in the trace argument of Deligne–Kazhdan–Vignéras, §C.1.

For a family indexed injectively by its underlying subspaces, `eq_index_of_same_sphericalCharacters` turns this subspace equality into equality of indices in the family of summands with spherical fixed lines.

`RestrictedTraceSummand.nonempty_equiv_presentedLocalFactor` pulls the
isotypy equivalence back through the inverse matrix chart. Composing the
two charts gives the identity on the presented action, so the result
identifies the local factor directly over the matrix completion.
