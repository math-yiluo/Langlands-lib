# A Galois-fixed split component of \(\mathrm{Res}_{L/K}\mathrm{GL}_n\)

Let \(L/K\) be a finite separable field extension, \(n > 0\), and
\(W_n = \mathrm{Res}_{L/K}\mathrm{GL}_n\) the Weil restriction of the base change of
\(\mathrm{GL}_n\). Each \(K\)-automorphism \(\sigma\) of \(L\) acts on \(W_n\) by
`unitGaloisAut K L GLₙ σ`. This module shows that every central split torus of
\(W_n\) is fixed by this action. It then packages the central split torus data
taken by `GeneralLinearRationalEllipticTwistedTraceFormulaStatement`, the simple
twisted trace formula with rational σ-elliptic support. That statement assumes a
central split torus \(i : T \to W_n\) with \(i \circ \sigma = i\), together with
connected reductivity of \(W_n\).

Mathematically, the centre of \(W_n\) is \(\mathrm{Res}_{L/K}\mathbb{G}_m\), and its
maximal \(K\)-split subtorus is the diagonal \(\mathbb{G}_m\) of scalar matrices with
entries in \(K\). The Galois action on \(W_n\) fixes it pointwise. The Lean proof
works with an arbitrary central split torus and never identifies the centre.

## Matrices of points under base change

The module uses `GeneralLinearWeilAdelicLocalization.affinePointsEquiv_baseChange` from
`Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationProof`. Let \(T\) be an
\(L\)-algebra that is also a \(K\)-algebra, with compatible scalars. Then the matrix over
\(T\) of a \(T\)-point of \(\mathrm{GL}_{n,K}\) equals the matrix of the corresponding
point of \(\mathrm{GL}_{n,L}\), read through `GeneralLinear.baseChangeIso`.

## Split components, exponent characters and scalars

- `isSplitComponent_comp_iso`: composing a split component with an isomorphism
  of group schemes gives a split component. The Library states the same fact as
  `IsSplitComponent.comp_iso` in
  `Langlands.Representation.Exponents.GeometricLemmaExponentTransfer`, a module of
  representation theory that this group-scheme module does not import.
- `gm_affinePointsEquiv_exponentCharacter`: on an affine test, the exponent
  character \(t \mapsto \prod_k t_k^{m_k}\) of the split torus
  \(\mathbb{G}_m^I\) takes this monomial value in the unit coordinates. The proof
  uses `splitTorus.pointsEquiv_exponentCharacter`.
- `affinePointsEquiv_scalarTorus`: the scalar torus of \(\mathrm{GL}_n\) sends a
  unit \(c\) to the scalar matrix \(c \cdot 1\). The proof uses the diagonal
  cocharacter description `GeneralLinear.scalarTorus_eq_diagonalCocharacter`.

## Central split tori are Galois-fixed

`unitGaloisPointHom_unitPointHom`: for a \(K\)-algebra \(C\), the Galois action on
the \(C\)-points of \(W_n\), i.e. on \(\mathrm{GL}_n(L \otimes_K C)\), fixes every
point extended from \(\mathrm{GL}_n(C)\). This is `TensorGaloisPoint.conjugate_extend`
read through the base-change point equivalence.

`central_app_eq_unitPointHom`: let \(\alpha\) be a central natural transformation
from the points of the split lattice torus \(\mathbb{G}_m^I\) over \(K\) to the
points of \(W_n\). Each value \(\alpha_C(\chi)\) then comes from a point of
\(\mathrm{GL}_n(C)\). The proof goes through the restriction adjunction.

1. `AffineWeil.counitTrans` turns \(\alpha\) into a central natural
   transformation \(\beta\) on \(L\)-algebras, with values in the base change
   \(\mathrm{GL}_{n,L}\). `AffineWeil.isCentralNat_counitTrans` keeps centrality.
   `homOfNat` gives the corresponding central homomorphism
   \(f : \mathbb{G}_{m,L}^I \to \mathrm{GL}_{n,L}\).
2. The scalar torus followed by the inverse base-change isomorphism is a split
   component of \(\mathrm{GL}_{n,L}\). This uses `GeneralLinear.scalarTorus_isSplitComponent`
   and `isSplitComponent_comp_iso`, and needs \(n > 0\). By
   `IsSplitComponent.exists_comp_eq_of_isCentral`, \(f\) factors through it by a
   character \(d\) of \(\mathbb{G}_{m,L}^I\). `splitTorus.characterLatticeEquiv`
   writes \(d\) as the exponent character of some \(m \in \mathbb{Z}^I\).
3. `AffineWeil.Rank.unitTrans_counitTrans` recovers \(\alpha_C(\chi)\) from
   \(\beta\) at the \(L\)-algebra \(L \otimes_K C\). Its matrix is therefore the
   scalar matrix of \(\prod_k \chi_k^{m_k}\). By `affinePointsEquiv_baseChange`
   and `GeneralLinear.affinePointsEquiv_naturality`, this is the image of the
   scalar matrix of \(c_0 = \prod_k \chi_k^{m_k} \in C^\times\) in
   \(\mathrm{GL}_n(C)\). The unit coordinates of \(\chi\) are read through
   `freeCharEquiv`.

`comp_unitGaloisAut_of_isCentral`: if \(i : T \to W_n\) is central and
\(T \cong \mathbb{G}_m^I\) for a finite type \(I\), then
\(i \circ \sigma = i\). The natural transformation of \(i\) is central by
`isCentralNat_of_isCentral`. By the previous two lemmas, the Galois
transformation fixes each of its values. `groupSchemeMap_comp` transports this
back to the morphism, and the isomorphism \(\mathbb{G}_m^I \cong T\) is cancelled.

## The trace formula data

- `exists_galoisFixed_isSplitComponent`: \(W_n\) has a split component fixed by
  the Galois automorphism attached to \(\sigma\). The split component is taken
  from `exists_isSplitComponent`.
- `isConnectedReductive_weilGroup`: \(W_n\) is connected reductive, by
  `AffineWeil.isConnectedReductive_restriction` applied to
  `isConnectedReductive_generalLinear` over \(L\) through the base-change
  isomorphism. This holds for every \(n\).
- `exists_galoisFixed_centralSplitTorus`: for \(n > 0\) there are a group scheme
  \(T\), a homomorphism \(i : T \to W_n\), a finite type \(I\) and an
  isomorphism \(T \cong \mathbb{G}_m^I\) with the following properties. Restriction
  of rational characters along \(i\) is injective with finite-index image, \(i\)
  is central, and \(i \circ \sigma = i\). Injectivity comes from
  `characterRestrict_injective_of_centralSplitTorusCharacter` with
  `centralSplitTorusCharacter`, and finite index from
  `IsSplitComponent.finiteIndex_range_characterRestrict`. Both use connected
  reductivity.
