# Hasse duality through a cocenter

Let \(i:I\to G\) be a homomorphism of connected reductive groups over a
number field. When the derived group of \(G\) is simply connected,
`cocenterHasseDuality` proves `Singular.CocenterHasseDuality` for \(i\).
For every cocenter quotient \(q:G\to T\) in that proposition, the
Hasse kernels of \(G,I,T\) admit pointed bijections with the complex
character groups of their respective `DualCentreSha` groups. The same
pairing on \(T\) makes both \(q\) and \(q i\) adjoint to their induced
maps on the dual side.

This is a consequence of the torus pairing and the comparison maps on
Hasse kernels. The construction has three steps.

1. For a group with simply connected derived subgroup, `cocenterHasseEquiv`
   gives bijectivity on the Hasse kernel. The comparison of fundamental
   groups in `cocenterClasses` gives bijectivity on `DualCentreSha` via
   `sha_bijective`. Thus `HasseCharacters.ofCocenter` pulls a pairing back
   along the quotient, with adjunction proved by `adjoint_cocenter`.
2. For any map \(I\to T\) to a torus, take a \(z\)-extension \(Z\to I\).
   The composite \(Z\to T\) factors through the cocenter of \(Z\).
   Use `torus_adjoint` on the resulting map of tori and pull the source
   pairing back to \(Z\). Both Hasse comparison maps for \(Z\to I\)
   are bijections, so `ofZExtension` descends this pairing to \(I\).
   Surjectivity on the Hasse kernel allows cancellation of \(Z\to I\)
   in the adjunction identity. This proves `adjoint_torus_target`.
3. Apply that result to \(q i\) and pull its target pairing back along
   \(q\). The finiteness assertions follow from `finite_dualCentreSha`.
   `HasseData.nonempty` then supplies the naturality identity for \(i\)
   used in `HasseCharacters.adjoint_of_simplyConnectedDerived`.

The pairings are chosen for each given diagram. No simultaneous choice
over all homomorphisms is asserted.
