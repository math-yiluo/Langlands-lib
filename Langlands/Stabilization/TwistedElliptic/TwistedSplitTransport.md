# Transporting a twisted split component

The twisted centre is the intersection of the centre with the fixed
subgroup of the twist. To compare its split components across a
twisted inner form, the module separates fixedness from maximality.

## Fixedness

Let \(a:A\to G\) and \(b:A\to G^*\) correspond after base change by
\(e=\operatorname{Int}(w)\psi\), with \(b\) central. The lemma
`TwistedSplitTransport.fixed_iff` proves that \(\theta a=a\) if and
only if \(\theta^*b=b\). Work first over the algebraic closure.
Centrality survives base change, so conjugation by \(w\) fixes \(b\).
Cancel that conjugation from \(ea=b\) to obtain \(\psi a=b\).
By `TwistedInnerForm.compatible` we have
\[
 \psi\theta a=\operatorname{Int}(r)\theta^* b,
\]
where \(r\) is the image of the origin. Conjugation by \(r\) fixes
\(b\) as well. Cancelling the isomorphisms and using faithfulness of
base change proves the equivalence.

## Maximality

`TwistedSplitTransport.transport` takes an ambient geometric
isomorphism, transfer of central split tori in both directions with
their domains unchanged, and equivalence of fixedness for corresponding
central maps. Let \(a,b\) correspond and let \(a\) be a twisted split
component. The forward transfer must send \(a\) to \(b\) by
faithfulness of base change. Thus \(b\) is central and split, and
the fixedness hypothesis puts it in the twisted centre.

Take any competing split torus \(c\) of the target twisted centre.
Transport it back to \(d\). Again fixedness puts \(d\) in the source
twisted centre, so `IsTwistedSplitComponent.exists_comp_eq` gives
a factorization through \(a\). After base change and composition with
the ambient isomorphism this same map of tori factors \(c\) through
\(b\). Faithfulness gives the factorization over the ground field, so
the image of \(c\) is contained in the image of \(b\). This proves
maximality.
