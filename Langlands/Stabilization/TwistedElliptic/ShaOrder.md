# Localization orders and changes of inner form

For a connected reductive group \(G\) over a number field, `HasShaOrder`
is the equality
\[
   \#\mathrm{ShaOne}(G)=\#\mathrm{DualCentreSha}(G).
\]
Here `ShaOne` uses triviality over the geometric adeles and
`Singular.DualCentreSha` is the degree-one localization kernel for
the complex dual centre in the coordinates of the chosen algebraic
fundamental group of \(G\).

Let \(H\) be given with a geometric inner isomorphism from \(G\), and
let \(a\) be a maximal torus and cover choice for \(H\). The additive
equivalence `innerCentreSha` identifies `Elliptic.CentreSha a` with
`Singular.DualCentreSha` for \(G\). In fact `Singular.innerFundamental`
identifies the two Galois modules of cocharacters modulo coroots.
Pullback along this identification gives the equivalence on localization
kernels by `Singular.centreTransport`.

Under `ConnectedTamagawaStatement`, `centreDuality_iff_shaOrder`
reduces `CentreDuality` in the coordinates of \(a\) to `HasShaOrder`
for \(G\). The forward implication uses `CentreDuality.kernel_card`.
Conversely both kernels are finite, so equality of orders gives a
bijection of underlying sets. A finite abelian group is noncanonically
isomorphic to its complex character group. Composing gives the set
equivalence needed by `centreDuality_of_sha`, which supplies the
degree-one comparison using `TorusResolution.ambientTate`.

This argument does not establish the order equality or construct a
canonical arithmetic pairing.
