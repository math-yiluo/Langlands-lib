# The two defects modulo geometric points

These lemmas apply `compare_defects` to a pair of factorizations satisfying `SpecialProduct`. In each case the geometric ratio of the defects on the cover comes from a geometric point of the covering torus, since its inclusion is closed. The ratio thus disappears on projection to adelic classes.

In `stable_classes` the first and final actions are those of the stable torus factors at $σ$ and $στ$. The intervening action is by the Galois translate of the factor at $τ$. The product formula is `stable_action_product`, and the three geometric points in the comparison are the values of the translating cochain at the three indices.

In `ambient_classes` the initial action is by the residual factor. `lift_residual` restricts it to the stable cover using `residual_on_lift`. The product formula is `residual_product`, and the intervening action is by the Galois translate of the torus coordinate of the representative. The final translating point combines the inverse of the transported lift of the source twisting cochain with the ambient translating point and the geometric point supplied by the target toral twist. This accounts for both inner cochains in the ambient defect equation.
