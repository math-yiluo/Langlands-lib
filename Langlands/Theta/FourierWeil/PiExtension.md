# The direct sum homomorphism for the genuine extensions

This module constructs the group homomorphism of Fintzen–Kaletha, arXiv:2611.31396v1, Appendix A.8, Lemma A.8.9, p. 94. `MaslovIdentities` from Proposition A.2.5 is an input for the graph extensions.

First work over any field with two invertible, with a finite family of finite-dimensional symplectic spaces and a common coefficient homomorphism \(\chi:QW(k)\to A\). In graph coordinates `piGraphMap` sends \(((a_i,g_i))_i\) to \((\prod_i a_i,\bigoplus_i g_i)\). By `graphIndex_pi`, evaluating the graph cocycle of the sum on two block diagonal elements gives the product of the component cocycles after applying \(\chi\). This proves multiplicativity.

For finite fields take the common character to be `gammaTildeEight` and allow independent choices of the intermediate groups in `WeilFactor`. Using `WeilFactor.coords` on the source and target transports the formula to `piCover` on the actual quotient pushouts. On the central eighth roots this map is multiplication, and on the symplectic groups it induces `piIsometry`.

`piJacobi` pairs this homomorphism with `piHeisenberg` on the Heisenberg groups. Compatibility of `piHeisenberg` with the block diagonal action and the projection formula for `piCover` give the semidirect product law. The two component formulas are `piJacobi_left` and `piJacobi_right`.
