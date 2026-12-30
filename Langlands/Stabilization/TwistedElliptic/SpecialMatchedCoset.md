# Recovering the related coset

Let $x$ represent the first coset, and let $z$ match it under conjugation by $f=i'(l)y^{-1}$ on tests. The representative of the related coset is $z$ multiplied on the right by the constant point of $f$.

To see this, take a faithfully flat cover of finite presentation on which $x$ has a part $g$ in the original group. This gives a section of its coset, since the auxiliary torus lies in the stable subgroup. The definition of `Related` makes $y^{-1}g$ a section of the prescribed target coset. Matching gives $fgf^{-1}$ as a part of $z$, hence $fg$ as a part of the translated point. The two sections differ by the stable element $i'(l)$ on the left. The ratio of the representatives belongs locally to the target stable subgroup, and membership descends by `SubgroupFunctor.isFppfLocal_range`.
