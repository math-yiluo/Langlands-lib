# Representatives of torus cosets over the geometric adeles

`GeomAdelicCoset.nonempty_of_isTorus` gives a global point of a left coset
under a closed torus. The argument uses the split-torus case of flat descent
over a ring with trivial Picard group.

Over the geometric adeles the torus splits, since the base change factors
through the algebraic closure. `GeomAdeles.pic` and
`Cocycle.isTrivial_split_fppf_of_pic_trivial` make each torus cocycle on a
single faithfully flat cover locally of finite presentation a coboundary.

In detail, a local representative \(x\) gives the cocycle \(x_1 x_2^{-1}\).
The coset condition puts it in the subgroup. Closedness gives a monomorphism,
so the cocycle lifts uniquely. Write it as \(f_1 f_2^{-1}\). Then \(f^{-1} x\)
has equal pullbacks and descends to a point of the ambient group. It belongs
to the coset on the original cover, hence globally by descent of membership.
