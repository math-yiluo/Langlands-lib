# Commutativity of a toral centralizer

Let $I$ be a stable centralizer model with a torus resolution and a connected enlargement. Let $s$ be any maximal torus in the simply connected cover of the derived group of $I^\circ$. `Enlargement.toralCentralizer_commutes` proves that the subgroup of $I$ centralizing the image of $s$ is commutative. This allows one to vary $s$ while keeping the enlargement attached to the original resolution.

## The connected case

`commute_of_mem_coverTorusCentralizer` works over a field in a connected reductive group $A$. Write $\pi$ for the simply connected covering of its derived group and $d$ for the derived inclusion. Pull back the centralizer of $s$'s image along $d\circ\pi$. The monomorphism $d$ can be canceled, and the central isogeny theorem `torusCentralizer_comap` leaves the centralizer of $s$. By `maximalTorusCentralizer` this is $s$ itself.

For two centralizing points $x,y$ over an arbitrary test scheme, `LiftedConjugation.connectedLift` writes $y$ locally for the fppf topology as a central element times the image of a point $k$ of the cover. The image of $k$ still centralizes the torus, so $k$ belongs to $s$ by the pullback calculation. Thus $x$ commutes with both factors of $y$. Equality descends because the covering map is an epimorphism.

## Passage to the stable group

`LiftedConjugation.stableFactor` embeds $I$ as a closed subgroup of the connected enlarged stabilizer. The map from $I^\circ$ to $I$ is an open immersion, so `CentralFactor.derivedCover` gives a simply connected derived cover of the enlarged stabilizer using the same covering group. Pullback of torus centralizers along the two closed inclusions of $I$ shows that centralizing points of $I$ map into the centralizer in the enlargement. The connected case applies there, and monicity gives commutation in $I$.
