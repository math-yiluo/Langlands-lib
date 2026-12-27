# Fiber sums under a finite quotient

Let \(p:G\to H\) be a surjection of finite groups, \(K=\ker p\),
\(d=|K|\), and \(A,D\) representations of \(G\) over a commutative
ring. Take an upper two-cocycle \(a\) with values in \(A\), a function
\(e:H^2\to A\) satisfying the inflated cocycle identity, and a
one-cochain \(b:G\to A\) satisfying

\[
 d a(g,k)+b(gk)=b(g)+g b(k)+e(pg,pk).
\]

This is the relation suggested by inflation of arithmetic fundamental
classes in a Galois tower. The result here is internal to the Tate
construction for pairs. It assumes the displayed relation and
\(H^1(K,A)=0\). It derives the cochain correction without any
invertibility assumption on \(d\).

## The fiber identity

Put \(C(g,h)=\sum_{pt=h}a(g,t)\) (`fiberSum`). Sum the cocycle equation
over this fiber and translate it by \(k\) to obtain

\[
 g C(k,h)-C(gk,h)+C(g,pk\,h)=d a(g,k).
\]

Consequently \(U(g,h)=C(g,h)-b(g)-e(pg,h)\) satisfies
\(U(gk,h)=gU(k,h)+U(g,pk\,h)\). In `correction_exists`, the restriction
\(k\mapsto U(k,1)\) to \(K\) is a one-cocycle, hence equals \(kv-v\)
for some \(v\). The formula \(r(pg)=gv-U(g,1)\) is independent of the
lift by the cocycle identity. It gives
\(U(g,h)+r(pg\,h)=g r(h)\), which yields `fiberSum_change`.

## The tensor identity

Let \(x\in D\) with \(gx=X(pg)\). Then \(g X(h)=X(pg\,h)\), and
`orbit_norm` expresses the upper norm as \(d\sum_h X(h)\).
`cochain_change` gives \(w\in A\otimes D\) with

\[
 \sum_{t\in G} a(g,t)\otimes gt x+w
 = b(g)\otimes\sum_{h\in H}X(h)+gw
   +\sum_{h\in H} e(pg,h)\otimes X(pg\,h).
\]

The proof groups the first sum by fibers, takes
\(w=\sum_h r(h)\otimes X(h)\), and reindexes by left translation
before applying `fiberSum_change`. This is the analogue of
`TorusClass.tate_change` when the summation groups differ.
