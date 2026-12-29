# Marked comparison for a centralizing reference matrix

For a matrix pairing $P$ write $j_P$ for the full torus embedding. A `TwistCoordinate` relative to a matrix $s_0$ is a dual torus point $t$ with
$$ s_U=j_P(t)s_0,\qquad j^*((r^*t)^{-1})=\kappa. $$
Here $r$ is the covering torus map and $j$ is the inclusion of its fixed torus. The inverse follows the vertex convention of `MarkedCompatibility`. This is a normalization on a single marked datum. The comparison below uses a common $s_0$ commuting with the ambient dual group, as in the untwisted case with $s_0=1$.

`aligns_full_of_lift` refines the geometric construction of `MarkedLift`. For a lift of a marking with full torus isomorphism $f$, use the conjugation comparison of the ambient dual model. The inverse conjugating matrix $x$ aligns the markings and carries every $j_P(t)$ to $j_Q((f^{-1})^*t)$. The norm square ensures alignment. The covering square shows that evaluation on a matching target fixed cocharacter recovers evaluation on the source cocharacter.

When $s_0$ centralizes the dual group, $s_U$ centralizes the full dual torus. Faithfulness of the embedding and separation by complex characters show that the ambient twist acts trivially on cocharacters. The orbit sum of length one in `PairTateOrbit` now implies that every cocharacter of the image torus is zero. In particular the integral differential is surjective.

For two coordinates $t,t'$ the relative twist at the alignment above has coordinate $(f^{-1})^*t\,(t')^{-1}$, since $x$ commutes with $s_0$. Its inverse vertex therefore evaluates to the source character divided by the target character on matching fixed cocharacters. By `RatioResidual` this proves `arithmeticTests_of_coordinates` at every absolute Weil level with the specified projection, ambient markings and common embedding. With functorial transport, `characterComparison_of_coordinates` uses `preCharacter` and `MarkedArithmetic` to deduce the marked comparison, which implies equivalence of the two notions of isomorphism and in the self case equality of the outer indices via `MarkedEquivalence`.

These results take the individual coordinates and matrix pairings as inputs. For a reference acting nontrivially on the ambient dual group, the cancellation of $s_0$ and the vanishing argument for image cocharacters need additional analysis.
