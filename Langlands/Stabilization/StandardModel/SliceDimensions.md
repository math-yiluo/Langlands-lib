# Counting labels by dimension

For a positive slice weight $a$, `SliceSpectrum.joint_card` counts the labels with first coordinate $a$ by the complex dimension of its tangent weight space. Conjugation by the inverse component representative preserves this space since the representative commutes with the slice torus. Its restriction is annihilated by $X^k-1$ for a positive $k$, hence semisimple over the complex numbers. Its eigenspaces span the weight space. They are the joint spaces of `SliceLines`.

For this fixed $a$, distinct labels have distinct eigenvalues. Their spaces are independent, and every nonzero eigenspace contributes a label because `joint_line` also gives the opposite occurrence. The same theorem gives dimension one for each summand under the two matrix comparison hypotheses. `dimension_lines` computes the dimension by the injective direct sum map.
