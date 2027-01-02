# Pulling a central torus extension back to a z-extension

`CentralSequence.z_square` starts with a central torus extension
$K\overset{k}{\longrightarrow}B\overset{\pi}{\longrightarrow}H$
of connected reductive groups. Choose a z-extension
$Z\overset{b}{\longrightarrow}C\overset{r}{\longrightarrow}H$ and form
$A=B\times_H C$. The resulting square is

$$
\begin{array}{ccc}
A &\xrightarrow{p}& C\\
{\scriptstyle q}\downarrow &&\downarrow{\scriptstyle r}\\
B &\xrightarrow{\pi}& H .
\end{array}
$$

The maps $j=(k,1)$ and $a=(1,b)$ identify $K$ and $Z$ with the kernels
of $p$ and $q$, respectively. In particular $qj=k$ and $pa=b$.
`of_z` forgets the extra properties of a z-extension to give a central
sequence.

The proof checks stability of a central sequence under this pullback
in both directions. Flatness, surjectivity and local finite presentation
pass to the pullback of schemes. On points of every test scheme, the
pullback property identifies the kernel and lets us check centrality
in each coordinate. The inclusion is a monomorphism and represents
the same subgroup as the closed kernel, so it is closed.

The torus kernel of $p$ and reductivity of $C$ give connected
reductivity of $A$ by `IsConnectedReductive.of_torusKernel`.
The central surjection $p$ then transfers simple connectedness of the
derived group from $C$ to $A$. Thus $q$ is also a z-extension, with
the same induced torus $Z$ as $r$. This construction provides the square
used to descend the connected order identity.
