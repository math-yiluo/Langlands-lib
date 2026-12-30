# Trace products on the whole adelic group

`IntrinsicTraceProductStatement` specializes the product criterion of
`ConnectedTraceProduct` to the full subgroup of the adelic points of
\(A\). Fix a connected reductive group \(G\) over a number field \(F\).
One family of parameter volumes indexed by place, dimension and radius
must serve for every connected reductive \(A/F\) with the same geometric
character module as \(G\), including its Galois action. For each positive
\(v\) with `HasConnectedOrder hA v` and each closed matrix representation
of \(A\), one asks for a measure \(da\) with `IsCovolume da v` and a
presentation `IsTraceProduct ⊤ ρ vol da`. Thus the global mass in a
fundamental logarithmic strip, the small ball limits at each place and
the unit limit of the outside measures all refer to the same measure on
\(A(\mathbb A_F)\).

`ConnectedTraceProductReductionStatement` asks for the implication from
this assertion to `ConnectedTraceProductStatement`. Its origin is the
restriction of a closed matrix representation of an ambient group \(H\)
along a closed inclusion \(a:A\to H\). The matrix coordinates agree on
\(A\), so one expects exactly the same parameter volumes and Gram
determinants. The conclusion asks for the product presentation on the
image of \(a\), with pushforward into \(H(\mathbb A_F)\), and keeps the
covolume condition on \(A(\mathbb A_F)\). The implication isolates this
change of coordinates from the arithmetic covolume assertion.
