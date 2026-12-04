# Sections and stalks of ordinary pullback

Let \(f : X \to Y\) be a continuous map, \(R\) a commutative ring and \(F\) a
sheaf of \(R\)-modules on \(Y\). Write \(f^{*}\) for the ordinary inverse image
`TopCat.Sheaf.pullback (ModuleCat R) f`.

## Declarations

- `pullbackOpenSection f F U : F(U) ⟶ (f^* F)(f^{-1} U)` pulls a section back
  to the inverse-image open. It is the composite of two maps. The first is the
  unit of the presheaf inverse image adjunction at \(U\). The second is the
  sheafification map from the presheaf inverse image to \(f^{*}F\).
- `pullbackOpenSection_eq_unit`: `pullbackOpenSection f F U` is the
  component at \(U\) of the unit \(F \to f_{*} f^{*} F\) of the sheaf
  adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction`. The adjunction
  `Functor.sheafPullbackConstruction.sheafAdjunctionContinuous` for
  `Opens.map f` has as unit the presheaf unit followed by the sheafification
  map. `Adjunction.unit_leftAdjointUniq_hom_app` compares its unit with the
  unit of the sheaf adjunction, and the comparison of left adjoints is the
  isomorphism `TopCat.Sheaf.pullbackIso`.
- `pullbackOpenSection_germ`: for \(x \in f^{-1}(U)\), the germ at \(x\) of the
  pulled-back section is the image of the germ at \(f(x)\) of the original
  section under `Langlands.DeligneFormalSpace.inverseImageStalkIso`. Given `pullbackOpenSection_eq_unit`, this
  is the germ property `Langlands.DeligneFormalSpace.inverseImageStalkIso_germ`
  of the Library.
- `pullbackOpenSection_naturality` and `pullbackOpenSection_restrict`: the
  construction is natural in morphisms of sheaves and compatible with
  restriction to a smaller open. Both follow from naturality of the two
  defining maps.
- `exists_globalSection_of_locally_represented_germs`: let \(g\) choose an
  element of the stalk of a sheaf at every point of \(X\). Suppose every point
  has an open neighbourhood with a section whose germs are the chosen elements
  at all points of that neighbourhood. Then a global section has these germs.
  Two such local sections have the same germs on the intersection, so they
  agree there. The sheaf condition glues them to a section on the union, which
  is all of \(X\).
