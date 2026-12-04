# Isolation of a constituent with a prescribed family of Hecke characters

Two finite trace expansions are indexed by finite types \(I\) and \(J\), with fixed complex coefficients \(a_1\colon I\to\mathbb C\) and \(a_2\colon J\to\mathbb C\). There is a family of places \(P\), which may be infinite. At each place \(p\) there is a monoid \(M_p\), standing for a local Hecke algebra or its unramified elements, with multiplicative characters \(\chi_1(p,i),\chi_2(p,j)\colon M_p\to\mathbb C\). The full Hecke label of a summand is its family of characters at all places.

## Declarations

- `FiniteProductHeckeComparison χ₁ χ₂ a₁ a₂ c` says that for every finite set \(T\subset P\) and every choice of local elements \(h_p\in M_p\),
  \[\sum_{i\in I} a_1(i)\prod_{p\in T}\chi_1(p,i)(h_p) = c\sum_{j\in J} a_2(j)\prod_{p\in T}\chi_2(p,j)(h_p).\]
  This is a comparison of two trace expansions at test functions equal to \(h_p\) at the places of \(T\) and to the unit at the other places of \(P\). The scalar \(c\) is fixed.
- `exists_matchingProductHeckeCharacter`: assume the comparison holds. Assume also that \(i_0\in I\) has \(a_1(i_0)\ne0\) and is the only left index with full label \((\chi_1(p,i_0))_p\). Then some \(j\in J\) has \(\chi_2(p,j)=\chi_1(p,i_0)\) at every place \(p\) and \(a_2(j)\ne0\).

## Proof

The proof is a finite selection followed by linear independence of characters. For every left or right index whose full label differs from the selected one, the proof chooses one place where they differ. These finitely many places form a finite set \(T\). An index has the selected label at all places if and only if it has it at the places of \(T\). At each place of \(T\), distinct characters are linearly independent (`linearIndependent_monoidHom`). The Library's `sum_twoFamilyLabelFibre_eq` then equates the left and right coefficient sums over the fibre of the selected label. The left fibre is \(\{i_0\}\), so the right fibre sum \(c\sum a_2(j)\) equals \(a_1(i_0)\ne0\). Some \(j\) in the right fibre therefore has \(a_2(j)\ne0\).

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`, §4.4, proof of Proposition 4.11, formulas (4.17)–(4.21), printed pp. 129–130. There both sides of a trace identity are finite sums for fixed ramification, and the test functions vary in the unramified Hecke algebras at the places outside a fixed finite set \(S\). Clozel expands each side as a sum of traces at \(S\) times products of unramified Hecke characters, (4.19) and (4.21). He uses strong multiplicity one for \(D^\times\) to see that the characters on the left are distinct, and concludes that some constituent on the right has the characters of the chosen left constituent and a nonzero trace at \(S\). The theorem here is that final step for abstract finite expansions. Its places are the places outside \(S\), the left coefficient \(a_1(i)\) is the trace at \(S\), and uniqueness of the full label replaces Clozel's distinctness of characters. It does not prove the trace identity or the finiteness of the sums.
