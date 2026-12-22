# Transfer to the endoscopic Levi

`LeviRestrictionStatement` isolates two steps of Arthur, *A stable trace
formula I*, §9, pp. 116–119 and 127–128. A surviving summand in (9.4)
requires local Levi correspondence. An identity of transfer factors
with a constant scalar gives the same identity after evaluation on
stable linear forms.

## One fibre

The source is a `Setting` with a global $K$-group, inner twist and
dual models. An `Ambient` supplies a global datum, realization and
transfer data for the given central character. In a fibre over a tuple
of endoscopic Levis we use the following local data.

* `LocalLevi` records $L_i\subset G_i^*$, its dual model, the datum on
  it, the auxiliary group $H_i=\widetilde L'_i$ and a choice of
  L-embedding into the L-group of $H_i$. The local endoscopic image
  relation in $L_i$ is supplied as `images`. A row is a strongly
  regular point of $H_i$ with a strongly $G$-regular image. Matching
  with a source representative requires stable conjugacy of such an
  image with the representative in the quasi-split twist.
* `LeviRows` fixes this whole tuple, including the embeddings and
  finite transversals of the rational conjugacy classes in each
  matching set. `Restriction` relates the tuple to any ambient member
  of the fibre. The map into the auxiliary ambient group is a Levi
  inclusion after a possible central quotient. `point` and `full`
  describe the entire strongly $G$-regular locus there, and `image`
  identifies matching with the image relation of `TransferSetup.locus`.
  These are external compatibility laws of local descent.
* `change` is the character for replacing the inherited embedding with
  the fixed one on $H_i$, oriented as a multiplier of the inherited
  factor. See Langlands–Shelstad, *On the definition of transfer
  factors*, §4.4 and Arthur pp. 117–118. Thus `factor` is the product
  of the normalized local factors with these corrections. On matching
  pairs this gives the product of units
  [modified](CanonicalProduct.md). Nonmatching pairs give zero.

## Support and stable distributions

`SourceTests` uses the source levels, central character and normalized
orbital integrals of `Endoscopy.Global.PlaceTests`. `blockPoints` groups
the archimedean coordinates together, so `orbital` applies to tests on
the joint archimedean group. In stable orbital coordinates the modified
constant term `transfer` is the sum on p. 118 over the product of the
transversals, with coefficient `factor`.

`LocalLevi.Descent` is the external local Levi transport criterion used
on pp. 117–118. A point of $L_i$ strongly regular in $G_i^*$ stably
conjugate to a point of a local component of $G_i$ gives transport of
$L_i$ to a rational Levi of a component. The conclusion `Corresponds`
uses the frame definition [HasTransport](LeviObstruction.md).
The statement deduces this simultaneously at every place from a single
nonzero transferred test.

A stable test is recorded by its values on strongly $G$-regular
rows. When applying the result, the external stable descent assertion
is that these coordinates determine the stable test and the stable
form is linear on their image. The scalar conclusion holds on **any**
linear subspace of the row functions containing the two transferred
tests. It needs no expression for the distribution as a finite sum
of regular orbital integrals.
