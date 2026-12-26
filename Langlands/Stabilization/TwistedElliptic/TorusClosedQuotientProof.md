# Quotients of tori by closed subgroups over a field

`torusClosedQuotient` proves `TorusClosedQuotientStatement`: for a torus
\(T\) over a field \(k\) and a subgroup functor \(N\) of \(T\) represented by a
closed subgroup \(j:C\to T\), there are a commutative group scheme \(V\) that
is a torus and a homomorphism \(v:T\to V\) that is an fppf quotient of \(T\) by
\(N\). This is the statement of Milne, *Algebraic Groups* (2017), §12.e, that a
quotient of a torus is a torus, together with the existence of the quotient.

The proof assembles results of the Library:

1. \(C\) is of multiplicative type in the relative (fppf-local) sense, by
   `NormalSubgroupMaximalTorus.isRelativeMultiplicativeType_of_isClosedSubgroup`.
2. \(T\) is a relative torus (`IsTorus.isRelativeTorus`), hence smooth and
   affine over \(k\), with connected geometric fibres since it is reductive.
3. \(j\) is central because \(T\) is commutative.
4. `relativeCentralMultiplicativeTypeQuotient` (the proof of
   `RelativeCentralMultiplicativeTypeQuotientStatement`) then gives an affine
   group \(Q\) and an fppf quotient \(q:T\to Q\) by the range of \(j\), which
   is \(N\).
5. Since \(q\) is flat, surjective and locally of finite presentation and
   \(Q\) is affine, `IsTorus.of_fppfHom` shows that \(Q\) is a torus, and
   `commGroupSchemeTargetOfFppfHom` equips \(Q\) with the commutative group
   law descended from \(T\); this is \(V\), with \(v=q\).
