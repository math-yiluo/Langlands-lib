# Inputs for the elliptic index

`EllipticIndexStatement` in `EllipticIndex` concerns the group
\[
 D(I,G)=\operatorname{coker}\bigl[H^1_{\rm ab}(\mathbb A_F/F,I)
 \to H^1_{\rm ab}(\mathbb A_F/F,G)\bigr]
\]
of Labesse, *Stable twisted trace formula: elliptic terms* (2004),
IV.1, p. 511. Here \(I\) is the stable centralizer of a
quasi-semisimple rational point and `R.d` is the order of
`R.DegreeOneCokernel` for a torus resolution `R`. The statement asks
for a finite cokernel at every quasi-semisimple point, for every
resolution. It compares orders only at elliptic points, allowing
arbitrary resolutions at both points (Lemma IV.1.3).

This module states three sufficient inputs and proves that their
conjunction implies `EllipticIndexStatement`. The first asks for
finiteness of the whole ambient group. The second compares resolutions
even at nonelliptic quasi-semisimple points. Resolution independence
allows the third input to compare just one pair of resolutions for
each pair of elliptic points admitting resolutions. This module does
not prove the inputs.

All three quantify over number fields \(F\) in a fixed universe, like
`EllipticIndexStatement`, and over connected reductive groups \(G\)
over \(F\).

## Finiteness of the ambient group

`AmbientClassFiniteStatement` says that `R.AmbientClassH1` is finite
for every closed subgroup \(i\colon I\to G\) with smooth affine \(I\)
and every `R : TorusResolution i`. This group is the degree zero
cohomology of `shiftedAmbient`, the complex of adelic classes
\([T_{\rm sc}\to T\to 1]\) in degrees \(-2,-1,0\). It depends only on the
part of `R` that concerns \(G\): a maximal torus \(T\) of \(G\), the
maximal torus \(T_{\rm sc}\) of the simply connected cover of the
derived group with
\(T_{\rm sc}=(\pi_G d_G)^{-1}(T)\), and the map \(r\). By Labesse
(2004), I.2, p. 479, the complex \([T_{\rm sc}\to T]\) represents
\(G_{\rm ab}\), and `EllipticIndex` identifies this group with
\(H^1_{\rm ab}(\mathbb A_F/F,G)\). That group is finite for connected
\(G\): Labesse, *Nombres de Tamagawa des groupes réductifs
quasi-connexes* (2001), remark after Théorème 3.5, p. 425.

For the identity inclusion `𝟙 G`, the statement gives the finiteness
of `R.AmbientClassH1` that is part of the third clause of
`ConnectedTamagawaStatement` in `ConnectedTamagawa`.

## Independence of the resolution

`ResolutionIndexStatement` says that `R.d = S.d` for any two torus
resolutions `R` and `S` of the stable centralizer of the same
quasi-semisimple point. Labesse (2004), I.2, p. 479, explains the
independence of \(G_{\rm ab}\) from the choice of \(T\). In IV.1,
p. 509, the relative object \([I_{\rm ab}\to G_{\rm ab}]\) is
represented by the square
\([S_{\rm sc}\to S]\to[T_{\rm sc}\to T]\). With \(v:T\to V=T/S\)
and \(r:T_{\rm sc}\to T\), the relative complex of tori `R.tori` is
\([S_{\rm sc}\xrightarrow{f}T_{\rm sc}\xrightarrow{v r}V]\),
as explained in `TorusResolution`.

To form the degree-one map, `EllipticIndex` keeps the two rows
separate. Replacing \(S\) by \([T\xrightarrow{v}V]\) in the first
row and shifting both rows gives
\[
 [S_{\rm sc}\xrightarrow{r f}T\xrightarrow{v}V]
 \xrightarrow{(f,\,\mathrm{id}_T,\,1)}
 [T_{\rm sc}\xrightarrow{r}T\to 1].
\]
Here the source is `R.shiftedStable`, a model for the shifted
\(I_{\rm ab}\). On adelic classes the target is `R.shiftedAmbient`
and the map is `R.shiftedInclusion`. Its `onH0` gives the map on
degree-one abelianized cohomology. To deduce resolution independence
from the intrinsic description, one must identify these maps for all
resolutions with the same map induced by \(I\to G\). Compatible
identifications of source and target then identify the images and
hence the cokernels. The second input asks only for the resulting
equality of orders.

## Comparison of elliptic points

`EllipticComparisonStatement` says the following for elliptic rational
points \(p\) and \(q\) of the same twisted space whose stable
centralizers both admit torus resolutions. Some resolution of the
first and some resolution of the second give the same order of the
degree-one cokernel. This is Lemma IV.1.3 of Labesse (2004),
pp. 511–512, for resolutions of one's choice. Its proof first compares
nested stable centralizers \(I_\delta\subset I_\eta\). It shows that
\(H^1_{\rm ab}(\mathbb A_F/F,I_\delta)\to
H^1_{\rm ab}(\mathbb A_F/F,I_\eta)\) is surjective, using
\(H^2(\mathbb A_F/F,S_{\rm sc}\to R_{\rm sc})=1\) for anisotropic tori.
It then passes to a special prenorm in the quasi-split inner form
(III.4.9), where abelianized cohomology does not change. Finally, in
the regular case, it compares
\(T^{\theta^*}\subset(G^*)^{\theta^*}\). This proof chooses its
tori, and the existential form of the statement leaves the choice of
resolutions open.

`EllipticIndexInputs` is the conjunction of the three statements.

## The reduction

`ellipticIndexStatement_of_inputs` derives `EllipticIndexStatement`
from `EllipticIndexInputs`. Let \(p\) be quasi-semisimple and `R` a
resolution of its stable centralizer.

- Finiteness: `R.DegreeOneCokernel` is a quotient of
  `R.AmbientClassH1`. The latter is finite by
  `AmbientClassFiniteStatement` applied to `stableι hG θ p` and `R`.
  The quotient map is surjective, so the quotient is finite.
- Equality: let \(p\) and \(q\) be elliptic and `S` a resolution
  for \(q\). Since `R` and `S` exist, `EllipticComparisonStatement`
  gives resolutions `R'` and `S'` with `R'.d = S'.d`. The point \(q\)
  is quasi-semisimple, since ellipticity includes this. Then
  `ResolutionIndexStatement` gives `R.d = R'.d` and `S'.d = S.d`.
