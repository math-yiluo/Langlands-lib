# Adelic classes of a finite level as idele classes tensor cocharacters

Let \(U\) be a commutative group scheme over a number field \(F\), and let
\(E\subseteq\bar F\) be a number field over which \(U\) is a split torus.
Write \(X=X_*(U_E)\) for the cocharacter lattice of \(U_E\) and \(C_E\) for
the idele class group of \(E\). The module `IdeleClassEvaluation` defines
the evaluation map

\[
\mathrm{tensorValue}\;U\;E : C_E\otimes_{\mathbf Z}X\longrightarrow
\mathrm{Classes}\,U,\qquad [b]\otimes x\longmapsto \text{the adelic class of } x(b),
\]

and proves it equivariant (`tensorValue_rho`). This module shows that the map
is injective and that its image contains every class of level \(E\). With
this, it proves that the adelic classes of an anisotropic torus have
vanishing second continuous cohomology. This is the vanishing clause of
`PreCharacterStatement`, an input to Labesse, *Stable twisted trace
formula: elliptic terms* (2004), §IV.3. At each finite level the argument is
the Tate–Nakayama isomorphism
\(H^2(\mathrm{Gal}(L/F),C_L\otimes X)\cong\hat H^0(\mathrm{Gal}(L/F),X)\).
The right-hand side vanishes because an anisotropic torus has no nonzero
invariant cocharacters.

## Main results

- `Adelic.tensorValue_injective`: for a torus split by \(E\), the
  evaluation map \(C_E\otimes X\to\mathrm{Classes}\,U\) is injective.
- `Adelic.levelClass_mem_range_tensorValue`: every class
  `levelClass U E p` of level \(E\) (the class of a point
  \(p\in U(E\otimes_F\mathbb A_F)\), defined in `ClassLevels`) is a value of
  the evaluation map.
- `Adelic.exists_levelRepresentation`: for an anisotropic torus \(U\) and a
  finite Galois level \(L\) splitting \(U\), there is a
  \(\mathrm{Gal}(L/F)\)-representation \(V\) with \(H^2(\mathrm{Gal}(L/F),V)=0\)
  and an injective equivariant map \(V\to\mathrm{Classes}\,U\) whose image
  contains the classes of level \(L\). Here \(V=C_L\otimes X_*(U_L)\) and the
  map is `tensorValue`.
- `Adelic.vanishesTwo_classes`: for an anisotropic torus \(U\) over a number
  field, `CoeffComplex.VanishesTwo (Gal F) (Classes U)`.

The module also contains auxiliary maps: `unitsLinearEquiv` (a
multiplicative equivalence onto a unit group as a linear equivalence of
additive groups), `classProj` (ideles onto the idele class representation),
`principalLinear` (principal ideles), and `idelePoints`. The last is the
linear equivalence \(\mathbb A_E^\times\otimes X\cong U(E\otimes_F\mathbb A_F)\).
It identifies \(\mathbb A_E\) with \(E\otimes_F\mathbb A_F\)
(`numberFieldAdeleTensorEquiv`) and then applies the coordinate equivalence
`Coordinates.evalEquiv` of the split torus \(U_E\).

## Proof

**Two compatibilities.** `idelePoints_principal` treats principal ideles:
on \(E^\times\otimes X\), the map `idelePoints` is the coordinate
equivalence over \(E\) followed by the inclusion
\(E\to E\otimes_F\mathbb A_F\). On pure tensors this is the naturality of
cocharacter values (`WeilGm.cocharacterValue_naturality`), because the
principal embedding \(E^\times\to\mathbb A_E^\times\) corresponds to
\(E\to E\otimes_F\mathbb A_F\). `tensorValue_rTensor` states that
`tensorValue` applied to the image of \(w\in\mathbb A_E^\times\otimes X\)
under \(\mathrm{classProj}\otimes 1\) is the level-\(E\) class of the point
`idelePoints w`. It is checked on pure tensors by `tensorValue_tmul`.

**Injectivity.** The functor \(-\otimes X\) is right exact, so
\(\mathrm{classProj}\otimes 1\) is surjective and every element of
\(C_E\otimes X\) has the form \((\mathrm{classProj}\otimes 1)(w)\). If its
value is trivial, then by `tensorValue_rTensor` and `levelClass_eq_one_iff`
the point `idelePoints w` is the image of a point \(q\in U(E)\). Write
\(q\) as the coordinate image of some \(z\in E^\times\otimes X\). Then
`idelePoints_principal` and the injectivity of `idelePoints` give
\(w=(\mathrm{principalLinear}\otimes 1)(z)\). Principal ideles have trivial
class (`classProj_comp_principal`), so the original element is zero.

**Image.** Given \(p\in U(E\otimes_F\mathbb A_F)\), write \(p\) as
`idelePoints w`. By `tensorValue_rTensor`, `levelClass U E p` is the value of
\((\mathrm{classProj}\otimes 1)(w)\).

**Vanishing in degree two.** In `exists_levelRepresentation` the
representation is \(C_L\otimes D\), where \(D\) is the descended cocharacter
representation `TorusPointsTensorGalois.latticeRepresentation F L U`. This
representation is free (`latticeRepresentation_free`). It has no nonzero
invariants, because \(U\) is anisotropic
(`latticeRepresentation_eq_zero_of_fixed`, module `ClassVanishing`). The
fundamental classes of \(L/F\) form a Tate class (`fundamentalTate`), so
`tensor_h2_subsingleton` of `ClassVanishing` gives
\(H^2(\mathrm{Gal}(L/F),C_L\otimes D)=0\). Injectivity and the image
condition are the two results above, and equivariance is `tensorValue_rho`.
Finally, `vanishesTwo_classes` chooses a finite Galois level \(L_0\) such
that \(U\) splits over every finite Galois \(L\supseteq L_0\)
(`exists_finiteGalois_isSplitTorus`), and applies `vanishesTwo_of_reps` of
`ClassVanishing` with `exists_levelRepresentation` at each such \(L\).
