# The inverse image of a maximal torus in a simply connected derived cover

`derivedCoverMaximalTorusComap` proves `DerivedCoverMaximalTorusComapStatement`:
for a connected reductive group \(G\) over a field \(k\), a simply connected
derived cover \(C\xrightarrow{\pi}D\xrightarrow{d}G\) and a maximal torus
\(t:T\to G\), there is a maximal torus \(t_{\rm sc}:T_{\rm sc}\to C\) whose range
is the inverse image of the range of \(t\) under \(\pi d\).

## Helper lemmas

- `range_subgroupIntersectionFst_eq_comap`: for homomorphisms \(p:P\to G\) and
  \(r:R\to G\), the range of the first projection
  \(P\times_G R\to P\) of the group-scheme pullback is the inverse image under
  \(p\) of the range of \(r\). Both inclusions are pointwise: a point of the
  pullback maps to a point of \(P\) whose image lies in the range of \(r\) by the
  pullback square, and conversely a point \(x\) of \(P\) with \(xp=zr\) lifts to
  the pullback through the universal property.
- `range_iso_comp`: precomposing a homomorphism with an isomorphism does not
  change its range.

## The proof

Take \(T_{\rm sc}=C\times_G T\), the group-scheme pullback of \(\pi d\) and
\(t\) (`subgroupIntersection`), with \(t_{\rm sc}\) its first projection.

1. `derivedCoverMaximalTorusPreimage` (the proved
   `DerivedCoverMaximalTorusPreimageStatement`) says that \(T_{\rm sc}\) is a
   torus; in particular it is commutative, so it is a `CommGroupScheme`.
2. \(t_{\rm sc}\) is a closed subgroup, being the base change of the closed
   immersion \(t\) (`isClosedSubgroup_subgroupIntersectionFst`), and its range
   is the required inverse image by `range_subgroupIntersectionFst_eq_comap`.
3. By `isMaximalTorus_of_torusCentralizer_eq` it remains to show that
   \(t_{\rm sc}\) is its own centralizer, and by
   `torusCentralizer_eq_range_of_baseChange` this may be checked after base
   change to an algebraic closure \(K\) of \(k\).
4. Over \(K\), `exists_selfCentralizing_sourceTorus_after_fieldExtension`
   (applied to the proved `maximalTorusCentralizer` and
   `derivedMaximalSplitTorus`) gives a torus \(j:A\to C_K\) with
   \(Z_{C_K}(A)=A\) and \(f:A\to T_K\) such that \(j\,\pi_K d_K=f\,t_K\).
   Since \(\pi_K\) is a central isogeny, centralizers of tori reflect through
   it (`IsCentralIsogeny.torusCentralizer_comap`); since \(d_K\) is a closed
   immersion, `range_subgroupIntersectionFst_le_torusCentralizer_of_reflection`
   shows that the pullback \(C_K\times_{G_K}T_K\) centralizes \(A\), and
   `range_subgroupIntersectionFst_eq_of_selfCentralizing` then identifies its
   range with the range of \(j\).
5. Base change commutes with the pullback
   (`subgroupIntersectionBaseChangeIso`, with `PreservesPullback.iso_hom_fst`
   for the first projection), so by `range_iso_comp` the base change of
   \(t_{\rm sc}\) has the same range as \(j\).
6. The base change of \(t_{\rm sc}\) is a closed subgroup, hence represents its
   range, so \(j\) factors through it
   (`SubgroupFunctor.IsRepresentedBy.liftOfLE`). Then its centralizer is
   contained in that of \(j\) (`torusCentralizer_le_of_factor`), which is the
   range of \(j\), equal to its own range; the reverse inclusion is
   `range_le_torusCentralizer`. This is the self-centralizing property after
   base change, which finishes step 3.

The proof needs a heartbeat limit of 1000000 for elaboration.
