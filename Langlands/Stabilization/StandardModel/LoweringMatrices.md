# Matrices lowering a finite filtration

A flag here is a descending sequence of subspaces starting with the
whole representation and reaching zero. A matrix lowers the flag if
it sends each term into the next one. `invariant F G` consists of
matrices whose conjugates by every element of \(G\) lower the same
flag. These matrices form a linear subspace closed under multiplication
and conjugation.

For \(X\) in this subspace and \(a\in G\), the successive operators
\(P_k=a^{-k}(aX)^k\) satisfy
\(P_{k+1}=(a^{-k}Xa^k)P_k\). Their images therefore lie in the
successive terms of the flag. This proves nilpotence of \(aX\)
without any invariance assumption on the flag itself.

For a nilpotent Lie module the lower central series gives such a
flag. Each matrix acting by an element of the Lie algebra lowers it.
