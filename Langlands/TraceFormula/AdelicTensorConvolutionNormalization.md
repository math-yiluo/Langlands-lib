# Adelic convolution with a prescribed archimedean Haar measure

Let two smooth compactly supported archimedean kernels be given, together with a compactly supported locally constant finite test. The archimedean convolution for any chosen Haar measure, tensored with that finite test, is a single adelic convolution of smooth compact tensors for any chosen ambient Haar measure. The right tensor retains the original finite test.

Choose a compact open subgroup fixing the finite test on the left. The finite-slice measure associated with its indicator and the ambient Haar measure is Haar on the infinite matrix group. The chosen archimedean Haar measure is a nonzero scalar multiple of this slice measure. Multiply the left archimedean kernel by that scalar and use the subgroup indicator as the left finite factor. `CompactSmoothAdelicGLTest.convolution_tensor_subgroupIndicator` and the scaling rule for the Bochner integral give the desired convolution.
