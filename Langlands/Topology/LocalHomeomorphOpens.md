# The opens as a dense subsite of local homeomorphisms

For a space `X`, `TopCat.LocalHomeomorphOver.opensInclusion X` sends an
open to its inclusion into `X`. A map over `X` between two such
inclusions is determined by the containment of the opens, which makes the
functor fully faithful.

The opens cover densely because every point of the domain of a local
homeomorphism lies on a section over some open of `X`. On a sieve on an
open, the jointly surjective criterion for coverage of its image sieve
is equivalent to coverage by the union of the opens in the sieve. These
two facts give the dense-subsite instance.

`opensSheafEquiv` applies the dense-subsite comparison lemma to obtain
an equivalence from sheaves on the open-set site to sheaves on the site
of relative local homeomorphisms. The inverse functor restricts along
`opensInclusion X`. The coefficient category is any category with limits
of the size of the opens of `X`.

This is the site comparison used in J. S. Milne, *Étale Cohomology*
(1980), III §3, discussion following Lemma 3.14 on printed p. 118
(one-based PDF p. 132, registered source `milne-1980-etale-cohomology`).
