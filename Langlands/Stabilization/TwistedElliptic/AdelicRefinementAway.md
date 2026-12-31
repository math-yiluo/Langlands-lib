# Descent of equality away from a place

`AdelicPair.Refinement.away_eq` proves the away equality for the projected representatives. The argument works for one inclusion at a time.

Fix a place $q$ different from $v$. The projection on adelic groups is open, so all points sufficiently close to the identity at $q$ lift after insertion at $q$. If such a point belongs to the first projected stabilizer, its lift belongs to the first original stabilizer by the preimage formula. Keeping only the $q$-coordinate of the lift produces an element of the subgroup away from $v$. By the assumed inclusion this element belongs to the second stabilizer. Projection and evaluation at $q$ recover the starting point, now in the second projected stabilizer.

To extend this inclusion from a neighborhood to the entire local group, use the connected reductive closed models over the completion. Each equation of the second model restricts to a regular function on the first model vanishing near the identity. Its coordinate ring is a smooth domain. The local separation theorem for algebra points forces each such function to be zero. Thus the inclusion holds everywhere, without any surjectivity assumption on adelic points. Finally, placewise membership and the identity coordinate at $v$ give the required inclusion of adelic subgroups.
