# Ordinary trace of a sum of globalization tensors

`generalLinearGlobalizationTensorSumTrace` gives the ordinary simple geometric expansion of a finite linear combination of globalization tensors with one smooth compactly supported archimedean kernel. Every finite tensor has vanishing constant terms at a common retained place and regular elliptic support at another supplied retained place. The integrated operator of the sum is trace class and has cuspidal range.

The proof combines the compact finite factors into a single compact finite test. Slicing at the cusp place gives a finite linear combination of local functions whose constant terms vanish. The same calculation works after both adelic translations, so `generalLinearRadicalIntegralVanishing` gives the radical integrals required by the simple trace formula. At the elliptic place the support of the sum lies in the union of the supports of the terms. In each term a nonzero finite tensor requires a nonzero value of the local test there. The ordinary trace formula for smooth tensors applies to the combined test.

The geometric expansion uses the ordinary simple trace formula of Henniart–Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)*, §7.2. The finite tensor calculation gives the support and constant-term hypotheses in the form needed to apply that formula.
