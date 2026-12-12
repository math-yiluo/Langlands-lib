# Rational conjugacy under a proper projection

`rationalConjugacyGeometry_of_isProperMap` transfers two geometric hypotheses of the simple trace formula through a proper homomorphism of locally compact groups. Suppose a discrete subgroup Γ of G maps onto Λ in H. For δ in Γ, assume the image of δ has closed orbit in H and the quotient of its centralizer by its intersection with Λ is compact. Then δ has both properties in G relative to Γ.

This is a consequence of the compact bound for conjugators in `exists_isCompact_twistedConj_mem`, specialized to the identity twist. Given compact K in G, apply that bound to its image. Lift the rational factor and take the compact inverse image L of the bound under the proper map. Every x with x⁻¹δx in K has the form gy for g in Γ and y in L. Then g⁻¹δg belongs to the intersection of Γ with L K L⁻¹, which is finite by closed discreteness. Choosing one rational conjugator per value gives a compact bound for x modulo the rational centralizer.

For K equal to the singleton of δ, intersect this bound with the closed centralizer to obtain compact representatives of its rational quotient. For general K the bound shows that the orbit map from the left quotient by the centralizer has compact preimages of compact sets. This continuous map is therefore proper and its image is closed.
