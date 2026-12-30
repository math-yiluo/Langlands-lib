# Adelic classes of a quotient by a torus

The helper `TorusQuotient.classes_exact` supplies the exactness hypothesis
of `MovingPair` for an fppf quotient $q:T\to Q$ with kernel a closed
subtorus $j:K\hookrightarrow T$. This is used to compare the indices in
Labesse, *Stable twisted trace formula, elliptic terms*, Lemma IV.1.3.

Over a splitting field, `retraction` extends the individual coordinates of
an isomorphism of $K$ with a product of multiplicative groups. Surjectivity
of restriction of characters gives a map $r:T\to K$ with $rj=1_K$.
The homomorphism $t\mapsto t/j(r(t))$ kills $K$, so `descend` applies fpqc
descent for group homomorphisms to obtain $s:Q\to T$. Cancelling the
quotient map proves $qs=1_Q$. These two identities and the formula for
$sq$ are recorded in `splitting`.

Over a number field we apply this construction after extension to the
algebraic closure. Geometric morphisms act on adelic classes modulo
diagonal geometric points by `PairLift.onClasses`. The splitting identities
therefore give injectivity on the left and surjectivity on the right. If a
class $x$ maps to the identity, the formula for $sq$ gives $x=j(r(x))$.
The reverse inclusion follows from triviality of $qj$. Only the original
maps $j$ and $q$ need to be defined over the number field.
