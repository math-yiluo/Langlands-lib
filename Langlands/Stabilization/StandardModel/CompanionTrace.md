# The companion character and the negative eigenspace

In the doubled case of Arthur, *The Endoscopic Classification of
Representations*, §5.2, pp. 265–268, (5.2.12) is the difference of two
terms for the companion group, with coefficient $1/8$. In the proof of
Lemma 5.4.4, §5.4, p. 293, Arthur identifies it with (5.4.11). Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, §6.4, pp. 184–185, (6.4.21)–(6.4.22), uses the involution of the
regular Weyl element in the same way.

## Trace calculation

`CompanionAction` takes an integrated action $I$ on a complex Hilbert
space with trace-class test operators, as in `Global.TestAction`, and a
bounded linear involution $R$ commuting with the group action. In the
application these are the induced representation of the Siegel Levi and
the normalized self-intertwiner. Write $K=\ker(R+1)$. The statement
`CompanionTraceStatement` gives `Formula`, including trace-class
membership and the identities

$$
 \tfrac18\bigl(\operatorname{tr} I(f)-\operatorname{tr}(R I(f))\bigr)
 =\tfrac18\operatorname{tr}((1-R) I(f))
 =\tfrac14\operatorname{tr}(P_K I(f)\iota_K).
$$

Here $P_K$ projects orthogonally onto $K$ and $\iota_K$ includes $K$.
The final operator is the restriction because $I(f)$ preserves $K$.

## Occurrences and component values

`Decomposition` provides an irreducible Hilbert sum decomposition of $K$.
Each occurrence is a closed subspace with a group action intertwining the
inclusion into the original space. `Characters` constructs integrated test
actions with the traces of these compressions. Their characters sum
absolutely at each test. Giving each occurrence weight $1/4$ yields the
companion difference above. This is the nonnegative expansion needed for
the supplementary trace argument. The calculation establishes the weight
per occurrence, without claiming integrality of the weighted multiplicities.

`ComponentIdentification` applies to the actual symmetric adelic Hecke
module. Its hypotheses identify the trace of $I$ on a product test with
the product of the two endoscopic factors, and the trace with $R$ inserted
with the product of the two operator factors. It concludes both component
identifications on every test, giving the same quarter trace for the
component difference. The selection of the induced action, its local
descent formulas and its irreducible splitting are inputs to this argument.
