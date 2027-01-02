# Consecutive links in an ordered derivative product

Take a complex normed space $E_Q$ for each parabolic $Q$ of a fixed Levi. At a fixed regular parameter write $M_{Q|R}:E_R\to E_Q$ for the change of parabolic. In the application $X_i=(Q_i,R_i)$ is an oriented adjacent pair and $D_i:E_{R_i}\to E_{Q_i}$ is its normalized directional derivative. The algebraic comparison works for any such pairs and maps.

`OrderedIntertwiners.word` multiplies the endomorphisms
$$M_{P|Q_i} D_i M_{R_i|P}$$
in increasing slot order. Multiplication is composition, so the last factor acts first. `linked` with target $P$ and the list of all indices in order gives
$$M_{P|Q_1}D_1 M_{R_1|Q_2}D_2\cdots M_{R_{m-1}|Q_m}D_m M_{R_m|P}$$
for $m>0$. The diagonal and composition laws make the first link the inverse of $M_{Q_1|P}$. `OrderedLinksStatement` asserts equality of these two expressions, the identity in degree zero and a version for an arbitrary sublist or list with repetitions and any target $Q$. The last equality is obtained by joining the two links on either side of $P$ into a single link, starting at the left of the list. This module states the comparison.

`axisWord` substitutes $D_i=\Phi_i'(\mathrm i s_i)$, where $\Phi_i$ is the adjacent operator in its single complex coroot coordinate. This differentiates with respect to the complex argument before evaluation at the imaginary point. Differentiating the pullback along the imaginary axis would introduce an extra factor $\mathrm i$. The definition uses Lean's total derivative function. Its interpretation requires differentiability and the identification of the adjacent intertwiner with $\Phi_i$ in that coordinate. The selector, projected coordinates and coefficient $\operatorname{vol}(\beta)/m!$ are separate from this unweighted word.

The formulas follow Müller and Wakatsuki, `muller-wakatsuki-2607-18870-v3`, SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, §§7–8, pp. 11–12, and Finis, Lapid and Müller, [§2.3, p. 179 and §2.4, p. 181](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p05-p.pdf#page=7), `finis-lapid-muller-2011-spectral-absolute`, SHA-256 `86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`. The first presentation comes from the adjacent ratio in the compatible family. The second is the operator part of $\Delta_X$.
