# Existence and translation invariance of the orbital sign

`orbitalSignExistence` proves `OrbitalSignExistenceStatement`, the existence,
uniqueness and translation clauses of `OrbitalSignStatement`. The argument
uses almost-everywhere quasi-splitness and leaves the value on the diagonal
undetermined.

## Finite support

Suppose a group $H$ is quasi-split and $Q$ is the model in a quasi-split
inner-form presentation of $H$. Both $Q$ and $H$ are quasi-split étale
inner forms of $Q$. Uniqueness over a semilocal ring, applied over the
ground field, gives an isomorphism $Q \simeq H$. Their split ranks agree,
so `kottwitzRankSign_of_quasiSplit` gives sign $1$ for this presentation.
For a connected reductive group over a number field, `almostAllPlacesQuasiSplit`
now gives `kottwitzRankSign_finite_support` for any family of finite-place
presentations.

## Comparison with a rational neutral centralizer

Let $p$ be quasi-semisimple and let $N$ be its neutral twisted centralizer.
By `neutralReductive`, $N$ is connected reductive. Suppose an adelic point
is locally quasi-semisimple and its finite-place neutral centralizers are
isomorphic to those of the diagonal point of $p$ outside a finite set.
The base change comparison in `adelicEndpointLocal` identifies the latter
with the localizations of $N$. Outside the union of the comparison exceptions
and the places where $N$ fails to be quasi-split, the local neutral group
is therefore quasi-split. Every choice of local sign there gives $1$.

`OrbitalSign.existsUnique_of_comparison` applies `exists_hasSign` with
this finite support bound. It obtains uniqueness from `hasSign_unique`
and `quasiSplitInnerFormModelUnique`, which remove the dependence on local
presentations.

For the diagonal point the comparison is the identity everywhere. For an
endpoint it follows from `adelicEndpointLocal`. The same result compares
the neutral groups of endpoints related by right translation at every
finite and real place. Applying `hasSign_eq_of_neutralIso` to the two
realized signs gives equality of their values.
