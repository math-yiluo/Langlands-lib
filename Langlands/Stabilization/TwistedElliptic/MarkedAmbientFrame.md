# A geometric frame from a twist-fixed conjugation

The point map `points` uses the geometric isomorphism of the underlying
group schemes. When conjugation by a twist-fixed point carries the full
torus onto another via an isomorphism $t$, the two induced maps obtained
by composing with the twists agree. `twist_conjugate` checks this on points
using injectivity of the second embedding and then uses faithfulness on
split tori.

For a frame, `Frame.twist_at` and `Frame.norm_at` evaluate the two
commutative squares on points. They supply the equations needed for
`Frame.carries` in one direction. Surjectivity on full torus points gives
the reverse direction by cancellation.

`ambient_frame_of_data` starts with the torus obtained by conjugating the old
one by $x$. The map from this new full torus back to the old one is
therefore induced by $x^{-1}$. It intertwines the twists, so `norm_iso`
produces the quotient isomorphism. The comparison of absolute pairs by
`pairs_iff` completes the frame and `Frame.carries` identifies its action
on the quotient. The construction uses the model and geometry clauses of
`TorusData`. In `ambient_frame` these come from `EndoscopicPairStatement`.
