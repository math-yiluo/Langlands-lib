# Reductivity of the stable centralizer's identity component

Write \(C\) for the full fixed group of \(\operatorname{Int}(p)\circ\theta\)
and \(I\) for the stable centralizer. Quasi-semisimplicity in characteristic
zero gives connected reductivity of \(C^\circ\) by the neutral centralizer
theorem. This is the fixed-group result of Kottwitz–Shelstad,
*Foundations of twisted endoscopy* (1999), Theorem 1.1.A(1), p. 13.

The proof applies `stableIdentityReductive_of_neutral`. It uses
`Centralizer.exists_stableIdentityIso` to identify \(I^\circ\) with
\(C^\circ\) over \(G\), then transports connected reductivity along
that isomorphism by `IsConnectedReductive.of_iso`. This argument
allows the stable centralizer itself to be disconnected.
