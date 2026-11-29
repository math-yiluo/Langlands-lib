# A matched pair of smooth adelic archimedean convolutions

`MatchedAdelicArchimedeanConvolutionStatement` starts with a prescribed family of smooth compactly supported convolutions at the actual upper infinite places of a cyclic extension. If the degree is at least two and the extension is unramified at infinity, this family occurs unchanged in a pair of matched archimedean tensors. The base completion measures are prescribed. The measures on the upper completed tensor algebras are those supplied by split matching.

At each base place, `splitInfiniteConvolutionMatching` gives the lower value and two smooth compact factors whose convolution is that value. The original upper factors and their values give the other side. `archimedeanConvolutionTensor` identifies the convolution of the two global smooth factors with the tensor of their local convolution values. It uses the product Haar measure of the corresponding actual completion measures.

This permits the archimedean test selected by a nonzero twisted trace to be matched while retaining its individual upper factors and the Haar measure of its integrated action.
