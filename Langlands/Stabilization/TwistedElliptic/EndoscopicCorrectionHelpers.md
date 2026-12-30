# Local constancy and descent for endoscopic corrections

The three lemmas in `WeylCorrection` address two requirements in
`PreIndex.Lift.Correction`. The families of homomorphisms must be locally
constant, and two families must have the quotient torus as their source.
The arguments below derive these facts from the geometric torus and
descent results in the Library.

## Conjugating a homomorphism

Let \(f:S_{\overline F}\to U_{\overline F}\) be a homomorphism of geometric
tori. In `lc_conjugate`, fix \(\sigma\) in the absolute Galois group.
The actions on the two cocharacter lattices are locally constant by
`Endoscopy.LocalDuality.isLocallyConstant_torusAction`. On a common
neighborhood of \(\sigma\), each \(\tau\) therefore acts on both lattices
as \(\sigma\) does.

For a cocharacter \(x\) of \(S\), put \(y=\sigma^{-1}x\).
Then \(x=\tau y=\sigma y\). Applying `FixedTate.action_comp` gives
\[
({}^{\tau} f)\circ x
  = \tau(f\circ y)
  = \sigma(f\circ y)
  = ({}^{\sigma} f)\circ x .
\]
The source splits over \(\overline F\), so agreement on cocharacters
determines the homomorphism. This proves local constancy for the conjugate
map itself.

## Descent through the quotient

`factor_v` starts from a homomorphism \(f:T_{\overline F}\to S_{\overline F}\)
whose value is the identity at every geometric point in the kernel of
the resolution quotient \(v:T\to V\). The identification `geomEquiv`
and the evaluation formula `FixedTate.at_base` convert this condition
into one on rational points over \(\overline F\).

The auxiliary lemma `factor_of_kernel_points` treats a flat surjective
homomorphism \(q:G\to H\) of split tori over an algebraically closed
field of characteristic zero. The scheme kernel is a closed subgroup
of \(G\), hence affine and locally of finite type. By `affineCartierSmooth`
it is smooth, hence reduced. Thus `hom_ext_rationalPoints` promotes
triviality on its rational points to triviality on the entire scheme
kernel, including every component. The map \(q\) is affine and therefore
quasi-compact. Together with flatness and surjectivity this allows
`FpqcHomDescent.hom` to construct the descended homomorphism.
For \(q=v_{\overline F}\) the cover properties follow by base change
from `T.R.quotient`.

## Making choices locally constant

In `choose_lc`, given a locally constant function \(f:X\to Y\) and
witnesses for a relation \(P(f(x),b)\) at each \(x\), choose one witness
for each element of the range of \(f\). The map to this range is locally
constant because its composite with the injective inclusion into \(Y\)
is \(f\). Composing with the choice function gives locally constant
witnesses. No topology on the set of witnesses is needed.
