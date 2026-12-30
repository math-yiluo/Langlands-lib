# Transferring a marking to an admissible index

`markedIndex` proves `MarkedIndexStatement` under the pair and transport
hypotheses in that statement. The starting point is an elliptic maximal
torus in the endoscopic group. Conjugating it geometrically to the
original marking gives Galois discrepancies in the endoscopic Weyl
group. To transfer the marking we need one twist-fixed conjugator whose
discrepancies induce those actions.

`fixedWeyl` realizes the Weyl actions in the neutral fixed group.
`weylLiftOfFixed` passes to the simply connected cover of its derived
group. With those lifts `regularWeylOfLift` constructs a regular point
whose Galois conjugates are carried back by the lifts. A rational
conjugate of this point supplies the required conjugator in
`regularWeylReduction`. Its discrepancies agree with the chosen lifts
up to the centralizer, which maps into the original torus.

`markedFrameOfTwist` uses this conjugator to construct an admissible
torus, descend its quotient identification with the prescribed torus
and compare the root pairs. `markedFrameReduction` then transfers the
dual character, proves ellipticity and constructs the related index.
The lift supplied by transport matches fixed cocharacters with equal
character values. This is the comparison needed for the subsequent
passage to Tate classes.
