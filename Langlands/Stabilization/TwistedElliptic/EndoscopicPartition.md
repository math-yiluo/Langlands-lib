# Partitioning the stable conorm classes

In Theorem V.4.2 of Labesse, *Stable twisted trace formula* (2004), pp. 528–529, the sum for a fixed endoscopic representative ranges over stable classes arising from admissible triples. The reindexing on p. 529 groups these classes by admissible pairs. The construction here uses elliptic triples throughout.

`A.Links B D p q` means that an equivalence from $A$ to $B$ has a compatible group isomorphism sending $p$ into the stable class of $q$. The points are rational for the central forms specified by $D$. `Relevant` selects the classes whose representative is linked to the conorm of an elliptic admissible triple. `ConormClasses` is this subtype of the stable class quotient. Allowing all compatible comparisons incorporates the variation of the marked torus. `Links.symm` and `Links.trans` transport the stable conjugacy by the inverse or the second isomorphism, using `EndoscopicChangeStatement`, `EndoscopicTransportStatement` and `EndoscopicAutomorphismStatement`.

`IsEndoscopicSystem D ω Q` requires one representative of each endoscopic equivalence class with bracket $\omega$, all with that bracket. `exists_system` takes representatives of a quotient. An `Arrangement` chooses a pair system $P$, a triple with exactly each chosen pair, and a comparison to a member of $Q$. `exists_arrangement` first replaces each representative of a pair system by the pair of an extending triple. This allows the torus resolution to change. The equivalence and bracket comparisons give another pair system and permit the choice of target in $Q$.

Under `EndoscopicPartition.Inputs` and the automorphism statement, `Arrangement.bijective` proves the bijection

$$\coprod_{a\in P}\operatorname{OrbitClasses}(a)\longrightarrow
  \coprod_{B\in Q}\operatorname{ConormClasses}(B).$$

Here the orbit uses the chosen comparison to the target of $a$. `links` forgets the particular automorphism in an orbit witness. Conversely `in_fiber` writes any comparison to that target as a source automorphism followed by the chosen map. If two lifted triples reach the same class, compose the first link with the inverse of the second and apply `AdmissibleTriple.corresponds_iff`. Uniqueness in $P$ now proves injectivity. For surjectivity, take a witnessing triple for the target class. Its bracket follows from naturality and restriction. Choose its representative in $P$ and compose links. Uniqueness in $Q$ identifies the target, so `in_fiber` supplies the desired preimage. This bijection concerns index sets and does not assume convergence of either expansion.
