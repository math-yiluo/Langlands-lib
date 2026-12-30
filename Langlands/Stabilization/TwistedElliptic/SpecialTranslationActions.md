# Toral actions after translating a factorization

These identities follow from the product and inner laws for lifted
conjugation. In `residual_action` the inverse of the central cochain can
be moved to the left, where it has trivial action. For `stable_twist`,
apply the action of the matched stable torus point to the Galois formula
on the cover. It carries the geometric correction $k$ to the conjugator
for the product. For `toral_twist`, first act on the diagonal point by the
geometric torus factor. Its action is inner by a diagonal lift, so the
result is still diagonal.

The calculation in `ambient_element` takes place in the target
enlargement. Write $c$ for the conjugate of the source centralizing
cochain, $b$ for the target centralizing cochain, $d$ for the Galois
discrepancy of the comparison, and $s,t$ for the matched and geometric
stable torus factors. Suppressing the cover projection, the defining
identity is $cd=bkt$. Since $c$ commutes with $s$ and $b$ commutes with
both $k$ and $s$, one gets
$$c s d=(s k s^{-1})(b s t).$$
The first parenthesis is the projection of the same conjugator that
occurs in the stable formula. The second gives the target residual
action.
