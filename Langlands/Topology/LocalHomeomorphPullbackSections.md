# Pulled-back global sections through the site of local homeomorphisms

Let \(f : S \to T\) be a local homeomorphism of topological spaces and \(R\) a
commutative ring. Write \(E_T\) for the equivalence `opensSheafEquiv T` between
sheaves of \(R\)-modules on the opens of \(T\) and on the site of local
homeomorphisms over \(T\). Its functor sends a sheaf \(F\) to a sheaf
\(\tilde F\) on that site. Write `post f hf` for composition with \(f\) and
`opensInclusion T` for the inclusion of opens as local homeomorphisms. The
restriction functor `restriction f hf R` applies the functor of \(E_T\), then
restriction along `post f hf`, then the inverse of \(E_S\).
`restrictionIsoOrdinary f hf R` identifies it with ordinary inverse image
\(f^{*}\).

## Declarations

- `topRestrictionArrow f hf` is the arrow
  \(\mathrm{post}(f^{-1}(T)) \to T\) of local homeomorphisms over \(T\). Here
  \(f^{-1}(T)\) is the largest open of \(S\), viewed as a local homeomorphism
  over \(S\), and \(T\) is the largest open of \(T\). The arrow is
  \(\mathrm{post}(k)\) followed by the counit of the adjunction
  `postPullbackAdjunction f hf` at \(T\). Here \(k\) is the component at
  \(T\) of `opensPullbackIso f`. It goes from \(f^{-1}(T)\) to the base
  change along \(f\) of the largest open of \(T\).
- `ofNatIsoRight_unit_app_top`: the unit of the adjunction between
  `restriction f hf R` and ordinary direct image at a sheaf \(F\), evaluated at
  the largest open, is the composite
  \(F(T) \to \tilde F(T) \to \tilde F(\mathrm{post}(f^{-1}(T)))\). The first map
  is the unit of \(E_T\). The second is restriction along `topRestrictionArrow`.
  The adjunction is `restrictionPushforwardAdjunction`, transported along
  `pushforwardIsoOrdinary`.
- `pullbackOpenSection_top`: `TopCat.Sheaf.pullbackOpenSection f F ⊤` is the
  composite of these two maps with the component of
  `restrictionIsoOrdinary f hf R` at \(F\) on the largest open of \(S\).

## Proof

`restrictionPushforwardAdjunction` is composed of three adjunctions: that of
\(E_T\), the adjunction on sheaves induced by `postPullbackAdjunction`, and
that of the inverse of \(E_S\). Its unit at \(F\), evaluated at \(T\), is
therefore the unit of \(E_T\), then restriction of \(\tilde F\) along the
counit of `postPullbackAdjunction`, then the inverse counit of \(E_S\). The
transport along `pushforwardIsoOrdinary` adds restriction along \(k\) and the
inverse unit of \(E_S\). A triangle identity of \(E_S\) together with
naturality of its counit shows that the inverse counit, the restriction along
\(k\) and the inverse unit together give restriction along \(k\). The two
restrictions compose to restriction along `topRestrictionArrow`.

For `pullbackOpenSection_top`, `TopCat.Sheaf.pullbackOpenSection_eq_unit`
writes the pulled-back section through the unit of the ordinary
inverse-image adjunction. `Adjunction.unit_leftAdjointUniq_hom_app` factors
that unit as the unit above followed by direct image of the comparison of left
adjoints. That comparison is `restrictionIsoOrdinary`.
