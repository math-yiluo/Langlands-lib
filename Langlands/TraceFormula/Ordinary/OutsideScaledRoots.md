# Distinct restrictions in the chamber product

For the outside factors of Arthur, *A stable trace formula I*, §3, (3.7)–(3.8),
the same central weight can occur at several root indices. This module derives
a reindexing formula for a model where weight coordinates are
$w_\beta=k_\beta\operatorname{pr}_a\beta$, with all $k_\beta>0$. The scale
allows a change of root length. The identification of these vectors with
central weights of a particular group is a separate input.

`Chamber.scaledRoot` is $w_\beta$. `exists_representatives` chooses a subset of
any finite set of roots on which this map is injective and has the same image,
by taking a section of the surjection onto the image. `PartialL.rescale`
multiplies the scale by $k_\beta$ and keeps the function. `Chamber.pull` uses
that change at $\beta$ on the product indexed by $w_\beta$. Evaluating it at
$t$ corresponds to evaluating the old product at $k_\beta t$, also after
reflection.

For $L\le a$, `scaledRoot_active` and `image_active` identify the image of
the Levi subsystem inside a given set of roots by the condition
$w_\beta\in L^\perp$. Projection preserves the pairing with elements of $a$,
and positive scaling preserves its sign, so `scaledRoot_pos` reads chamber
membership from the weight. Under injectivity, `value_image` therefore rewrites
the selected product as a product over the image. The weights can have arbitrary
multiplicity inside their own factors.

`halfShift_image` compares two such injective subsets with equal image.
The image remains equal after intersection with the subsystem. The coordinates
$\langle w,x\rangle$ and $\langle w,x\rangle+\Lambda(w)/2$ both have the
required scaling by linearity. Applying the product identity at each coordinate
and at both arguments of the ratio gives equality term by term in the Levi
chamber sum. This algebraic equality uses no regularity hypothesis.
