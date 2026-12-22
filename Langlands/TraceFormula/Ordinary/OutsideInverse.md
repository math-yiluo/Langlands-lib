# Reflection for Satake products

For the chamber factor in Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–45, one can obtain both directions of a weight from a single meromorphic function under suitable hypotheses on the unramified classes.

`Satake.Weight.inverse` takes the inverse adjoint character and negates the twist scale. `Satake.Unitary` requires a Frobenius lift at each included place conjugate under the dual group to its inverse conjugate transpose. `Satake.StarCompatible` imposes the matrix compatibility of `Adjoint.StarCompatible` on the chosen weights at these places. Both assumptions persist after omitting more places. Evaluating the quotient polynomial on a witnessing lift and applying `Adjoint.StarCompatible.euler` gives the opposite local blocks.

`Products.inverse` uses conjugation of the convergent Euler products to continue the opposite products by $s\mapsto\overline{L(\bar s)}$. `PartialL.FiniteOrder.reflect` conjugates the two entire functions in a finite-order quotient and transports their cleared identity along punctured neighborhoods. Thus `Satake.FiniteOrder.inverse` also follows. `Products.chamber_inverse` applies the direct sum formula with these continuations for any representatives of the Satake classes.

At an original regular coordinate the reflected function is regular as well. `chamber_limit_inverse` therefore gives the limit of (3.7)–(3.8) there under the two matrix hypotheses and initial finite order. The analytic continuation and growth of the initial products, and the matrix hypotheses for a given automorphic label, remain inputs.
