# A transporter fixed by a pinned automorphism

`SignedRoot.fixed_alignment` works over an algebraically closed field with a split pinning and a pinned automorphism. Given a Borel pair whose two subgroups are preserved by the automorphism, it produces an ambient automorphism carrying the pinned torus to the given maximal torus and commuting with the pinned automorphism on the entire group.

The sum of the positive coroots gives a regular cocharacter. Its centralizer is the pinned torus and its parabolic is a Borel. Both are preserved. As in the alignment argument of `EndoscopicTorusModelProof`, conjugate this pair to the given one by a point $y$. Then $z=y^{-1}\theta(y)$ preserves both members of the pinned pair, so the simple transitivity of the Weyl action puts $z$ in the centralizer of the torus.

The remaining step adapts the Bruhat argument of `PinnedFixedBruhat` to a toral discrepancy $z$. Write $y=a\dot w q$ with the pinned Weyl representative, the specified opposite-cell condition on $a$, and $q$ in the Borel. Since $z$ belongs to the Levi, $qz$ is still in the Borel. Comparing the cells of $\theta(y)$ and $yz$ shows that the index permutation commutes with $w$. The pinned representative is therefore fixed. Uniqueness in this cell gives $\theta(a)=a$ and $\theta(q)=qz$.

Write $q=u l$ with the unipotent factor first and the Levi factor last. Uniqueness of this factorization gives $\theta(u)=u$ because $l z$ is in the Levi. Hence $y=x l$ with $x=a\dot w u$ fixed. The right factor $l$ centralizes the pinned torus. Conjugation by $x$ consequently has the same effect on that torus as conjugation by $y$, and it commutes with $\theta$.
