# Class orders from two quotients of one torus

Suppose $K\xrightarrow{j}V\xrightarrow{p}W$ and $S\xrightarrow{s}V\xrightarrow{q}Q$ are exact torus sequences over a number field. `CentralClassSquare.card` compares the class complexes for $p\circ s$ and $q\circ j$. They give the same total degree-zero order.

The proof uses a common complex in degrees $-2,-1$ with first term $C_K\times C_S$, second term $C_V$ and differential $(x,y)\mapsto j(x)s(y)$ on geometric adelic classes. The product action is discrete and the two projections are cochain maps. By `TorusResolution.TorusQuotient.classes_exact`, both quotient maps on classes are surjective. For the projection to $[C_S\to C_W]$, fixing $y$ and a compatible $v\in C_V$ determines $x$ uniquely by $j(x)=v/s(y)$. The other projection has the analogous property with $s$ and $j$ exchanged. The two pullback squares give the desired equality by `CoeffComplex.Map.bijective_of_cartesianPair`.

This comparison will apply to the preimage of a resolving maximal torus under a central extension.
