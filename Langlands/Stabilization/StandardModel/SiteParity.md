# A second simple site forces a sum of doubles

Arthur, *The endoscopic classification of representations* (2013), §5.2, p. 266, considers the difference (5.2.9) at a different simple datum. When the same parameter belongs there, the determinant character is trivial and $r=q$. On p. 268, the single double leaves just the original datum and its companion to consider. The corresponding unitary arguments are in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §6.2, p. 161 at (6.2.4)–(6.2.5) and p. 162 at (6.2.9).

`SiteParityStatement` isolates the determinant and multiplicity argument using `WeakGlobalization.LocalData.Simple` and the three patterns of `Signs.Pattern`. A site has a character and a Boolean target sign which jointly determine it. `SiteParity.Data` uses additive notation for characters, with the determinant of the dual equal to the negative determinant. For the two unitary embeddings the character group can be trivial. `Data.Supports` tests the determinant of a formal sum and the evenness of its multiplicities **only at the specified assembled entries** of sign opposite to the site's target. These are necessary tests in the intended application. No assertion of spectral occurrence or a lift follows from passing them.

`Closed` states two composition rules. For a product the determinants must sum to the prescribed character and each summand must satisfy the site's parity test. For induction the residual sum must pass both tests, and one may add any general linear sum together with its dual.

Suppose the assembly is certified by `Assembled`, the local multiplicities have one of the three critical patterns, and the first site $e$ has the prescribed sign and determinant. Then $e$ passes. For $b\ne e$, passing is equivalent to `Second`. This includes the following conclusions.

* The second target is opposite and there is at most one such passing site distinct from $e$.
* All multiplicities are two. Every inducing multiplicity and corresponding entry count in the general linear part is one. Every remainder is zero, the residual sum is empty and both site characters and the total determinant vanish.
* The number $q$ of inducing blocks, counted with multiplicity, equals $r$, the cardinality of the index type. In the regular pattern every entry has the first target sign and fails to have the second. The reverse direction is possible only for the symplectic double with $r=1$. For $r\ge 2$ the pattern is regular and $q\ge 2$.

The sufficiency direction concerns just these tests. The result does not construct a second site, identify its centralizer, or establish intertwining there.
