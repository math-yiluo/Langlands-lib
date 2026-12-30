# Detecting an action on the fixed cover torus

`fixedMap` is the geometric composite from the fixed torus of the simply connected cover through the cover torus to the ambient torus. Composing further with the ambient inclusion gives `fixedInclusion`. These composites express the restriction of a normalizer action to a torus for which the centralizer can be computed by `fixedTorusGeneration`.

Over a number field `fixed_cover_centralizer` identifies that centralizer with the ambient maximal torus. Represent the centralizer and then its centralizer by closed subgroups. The second contains both the twisted center and the image of the fixed cover torus, so generation gives the entire fixed torus in the double centralizer. Taking centralizers reverses this inclusion. The other inclusion follows from the containment of the fixed cover image in the fixed torus.

After base change, `quotient_mem_torus` applies this computation to two points agreeing by conjugation on the fixed cover torus. Their quotient lies in the ambient torus and acts trivially on the conorm quotient. Thus `carries_of_agreement` transfers the carried action between the two points.
