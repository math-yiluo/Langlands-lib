# Localization orders for unitary groups

Let \(F\) be a number field and \(G\) a connected reductive group over
\(F\). Suppose \(G_E\) is isomorphic to a general linear group over an
algebraic extension \(E/F\). Then the global Hasse kernel of \(G\) is
trivial and the order of the adelic localization kernel equals that of
the first localization kernel of the dual centre. The second assertion
is `HasShaOrder` in `ShaOrder`.

The argument for `shaOrder_of_linearSplitting` separates the two possible
sizes of the matrix index set.

* For a nonempty index set, choose an embedding \(E\to\overline F\) over
  \(F\). The two successive changes of base identify with extension from
  \(F\) to \(\overline F\). The isomorphism for change of base of the
  general linear group then gives `geometricLinearIso`. Apply
  `shaOrder_of_generalLinearForm` from `LinearOrder`. There is no
  requirement that the splitting isomorphism identify Galois actions.
* For an empty index set, every invertible matrix is the unique empty
  matrix on every test scheme. This identifies the split group with the
  trivial group scheme. Simple connectedness descends along the algebraic
  extension. The two conclusions follow from `ClassicalHasse`.

For a quadratic extension with a nonidentity automorphism,
`shaOrder_signedUnitary` applies this argument to the matrix model of
`SignedUnitary` in every dimension. `shaOrder_quasiSplitUnitary` applies
it to the separate `QuasiSplitUnitary` model of \(U(1,1)\). Each
application uses the corresponding group scheme's splitting isomorphism
and connected reductivity theorem. These are consequences of the general
linear case and do not require choosing local trivializations.
