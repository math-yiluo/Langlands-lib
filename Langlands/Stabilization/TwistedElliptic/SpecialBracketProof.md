# The bracket on an inner form

`specialBracket` proves [`SpecialBracketStatement`](SpecialBracket.md) by
applying [`specialBracketReduction`](SpecialBracketReductionProof.md) to six
results. They give the three parts of the calculation as follows.

* `innerLaws` supplies descent, factorization and the identities for lifted
  conjugation used to make `HasInnerAb` the graph of a homomorphism.
  `innerSmallNearOne` represents the class of \(g_0^{-1}g\) by the image of
  a torus point arbitrarily close to the identity for \(g\) near \(g_0\).
  This gives continuity.
* By `innerImageCovers`, each ambient class has the same image under
  `ambientToClasses` as a class computed on the original adelic group.
  A character matching the trivial character there therefore annihilates
  the entire ambient image, which is the condition for membership in \(K_1\).
* The descent in `innerLaws` and `specialSpaceStatement` gives existence
  and uniqueness of the right translate. The conjugation identities in
  `translateLaws` and the computation of classes in `transporterClassStatement`
  allow the reduction to compare transporters before and after translation.
  If \(b\) is the right translate of \(a\) by \(g\) and \(z\) is the class
  computed for \(g\), the result is
  \[
    \operatorname{classOf}(b)=
    \operatorname{classOf}(a)\,\operatorname{ambientToClasses}(z).
  \]
