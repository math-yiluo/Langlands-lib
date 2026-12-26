# Proof of descent on the critical fibres

The theorem `fibreDescent` proves `FibreDescentStatement`. It follows the reduction to the Levi subgroup of the connected fixed torus in Arthur, *The endoscopic classification of representations* (2013), §4.5, pp. 202–203, and the choice of a single regular element on p. 208. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Lemma 5.3.1, pp. 110–111, and pp. 134–135. The two conjuncts of the statement are proved by `chooseRegular` and `descend`.

## Choice of the regular element

`chooseRegular` proves `Choice`. Fix a component `x` and its representative `g`, the element `Quotient.out x`. The hypothesis of `Choice` has two cases.

- The identity component has torus coordinates. The power of `g` by the order of the finite component group lies in the identity component. `SigmaEnumerations` supplies the Weyl fibre `B.weyl` of the component. `TorusComparisonStatement` then says this fibre has size one, so any two of its elements are equal.
- The barred group has a `RankOneBlock`. The first conjunct of `RankOneStatement` gives a Weyl fibre of the component with exactly one regular element. Two regular elements of this fibre are therefore equal.

In both cases the fibre satisfies `AtMostOneRegular`.

## Constancy on the connected fixed torus

`viaLevi` shows $b(z v s) = b(z s)$ for every $v$ in the connected fixed torus, from the data of `Levi`. Take a source test $f$. The field `matching` gives a test at the intermediate stage for $v$ and one for $1$, and the field `induction` writes both evaluations as values of the common Levi form on their constant terms. By `compatible` both constant terms match $f$ under the single direct transfer. They therefore have equal stable orbital values, and the field `stable` gives equal values of the common Levi form.

## The endoscopic terms

`central` uses the second conjunct of `ParameterImageStatement`: the distinguished element is central in the centralizer. Every element of the identity component of the barred group is the image of an element of the centralizer, by surjectivity of the barred projection. So $z$, the barred image of the distinguished element, commutes with the identity component.

`transfer` identifies the translated term at each chosen elliptic representative $r$ with $b(z s)$. The field `based` conjugates $r$ by an element of the identity component to some $t s$ with $t$ in the torus $A$. `FixedTorusStatement` conjugates $t s$ by an element of $A$ to $v s$ with $v$ in the connected fixed torus. Since $z$ commutes with both conjugators, the invariance `iso` of $b$ moves each conjugation from $zr$ to the argument of $b$, and `viaLevi` removes $v$.

## Descent

`descend` proves `Descent` and uses the uniqueness in `FinitePlaceProductStatement` twice.

- Regular terms. Let $w$ be a regular element. `Operator` gives a regular element $j$ and a linear form $A$ equal to the operator at $j$, with the prescribed values on product tests. Uniqueness of the regular element gives $w = j$. Uniqueness of the linear form with given product values gives that $A$ is the operator form `X.op hs x`.
- Endoscopic terms. Let $r$ be a chosen elliptic representative. By `transfer` the term at $r$ is $b(z s)$. The field `product` gives the values of $b(z s)$ on product tests, and uniqueness identifies $b(z s)$ with the endoscopic form `X.endo hs (ψ.s * x)`.

The two arguments are independent and hold on the entire symmetric test space.
