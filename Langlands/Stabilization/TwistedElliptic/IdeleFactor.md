# The compact factor of idèle classes

This construction supplies `TorusClass.CompactFactor` for the group $C_E$ of idèle classes of a number field $E$. It is used for character extension on finite products of idèle class groups.

`scalarClass` is a continuous homomorphic section of the normalized absolute value. It takes the positive $[E:\mathbf Q]$th root and forms the idèle with this scalar at every infinite place and $1$ elsewhere. The formula for the absolute value in `PositiveRealIdeles` proves the section identity.

`ideleFactor` uses the compactness theorem of `NormOneIdeleClassCompact` for the kernel. On any compact subgroup the modulus attains its maximum. Translation by a subgroup element and by its inverse shows that each element has modulus one. Dividing a class by the section of its modulus retracts onto the kernel. The positive reals are torsion-free, and taking a positive $n$th root of the modulus followed by the section supplies division modulo the kernel for every positive $n$.

The theorem `Langlands.Endoscopy.Rigid.Global.LevelFirst.t2_ideleClasses` in [CompactIdeleImage](../../Endoscopy/Rigid/Global/CompactIdeleImage.md) gives Hausdorffness from closedness of the principal idèles. Here `ideleClasses_sigmaCompact` proves $\sigma$-compactness using the continuous surjection from the product of the compact kernel with the positive reals onto $C_E$.
