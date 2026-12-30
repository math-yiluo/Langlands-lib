# The change of central descent cochains

`LPair.Special.ratio_of_descent` compares a special pair cochain with a central cochain giving the same descent. In the decomposition from `LPair.special_decomposition`, the stable factor fixes the special point. The quotient of the two central factors therefore fixes it as well. The special centre theorem puts this quotient in the stable group.

For a specified identification by $y$, apply the comparison to the two special pairs witnessing the inverse identification. Multiplication with the discrepancy of that identification gives the corresponding discrepancy for arbitrary central descent cochains $b,b'$. The adjusted conjugator is $f=i'(l)y^{-1}$ with $l$ in the target stable group. In `adjusted_change` the two additional stable factors remain in that group, and $b'_σ$ commutes with them. Hence
$$
(b'_σ)^{-1} f b_σ σ(f)^{-1}\in I_r.
$$
`adjusted_factors` applies `RationalGeometric.stable_factor` to this element. The choices of the two lifts depend only on its value, so local constancy passes to the two geometric cochains.
