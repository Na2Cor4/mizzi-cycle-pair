# Vertex-disjoint cycles in unstable asymmetric graphs

**Theorem.** Every finite, connected, asymmetric, unstable simple graph contains vertex-disjoint simple cycles of lengths $k$ and $2k$ for some odd $k\ge 3$.

Russell Mizzi conjectured that both lengths occur. The theorem below gives a single construction of the two cycles and proves that they have no vertex in common. It addresses the unstable asymmetric graph part of the conjecture in Section 7. [Mizzi's paper, version 4](https://arxiv.org/html/2603.27559v4#S7) · [Formal theorem](MizziConjecture.lean#L2084) · [中文证明与算例](README.zh-CN.md)

## Check the proof

From this directory, run the following commands with Lean 4.36.0. The `lean-toolchain` file selects that release when using Elan. The proof uses only Lean's core library. [Lean installation](https://lean-lang.org/install/manual/) · [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

```sh
lean --version
lean MizziConjecture.lean
```

A successful run exits with code `0` and prints three axiom reports. The main theorem and the theorem exhibiting a 12-vertex example use `propext`, `Classical.choice`, and `Quot.sound`. The injectivity of the canonical lift uses `propext` and `Quot.sound`. [Declarations checked](MizziConjecture.lean#L2553)

## Proof

Write $u\sim v$ for adjacency. The **canonical double cover** of $G$ has vertices $(u,b)$ with $b\in\{0,1\}$. Each edge $uv$ gives two edges, from $(u,0)$ to $(v,1)$ and from $(v,0)$ to $(u,1)$. Every automorphism of $G$ acts simultaneously on both layers, and one may also interchange the layers. The graph $G$ is **unstable** if the cover has an automorphism outside this canonical subgroup. It is **asymmetric** if its only automorphism is the identity.

### 1. Find a permutation of odd prime order

If $G$ were bipartite, its double cover would consist of two disjoint copies of $G$. Indeed, for a proper coloring $c$, the value $c(u)+b\bmod 2$ is constant along edges of the cover. Each value gives one copy, which is connected. As $G$ is asymmetric, the only automorphisms of the cover would be the identity and the layer swap, contradicting instability.

Thus $G$ has an odd cycle. From any vertex, one can walk to this cycle, go around it and return along the same path. The resulting odd closed walk joins the two lifts of that vertex in the cover. Together with connectedness of $G$, this makes the cover connected. Its bipartition is therefore unique up to exchanging sides. Composing an extra automorphism with the layer swap if necessary gives a nonidentity automorphism preserving both layers.

A layer-preserving automorphism is a pair of permutations $(a,b)$ satisfying $u\sim v \iff a(u)\sim b(v)$. These pairs form a finite nontrivial group $T$. Swapping the layers induces the automorphism $\iota(a,b)=(b,a)$ of $T$. A fixed pair has the form $(a,a)$ with $a$ an automorphism of $G$, so the identity is the only fixed element.

Consider $\psi(g)=g^{-1}\iota(g)$. If $\psi(g)=\psi(h)$, then $hg^{-1}=\iota(hg^{-1})$, hence $h=g$. Thus $\psi$ is injective and, by finiteness, surjective. Since $\iota(\psi(g))=\psi(g)^{-1}$, every $x\in T$ satisfies $\iota(x)=x^{-1}$. In particular, every pair has the form $(a,a^{-1})$. An element of order two would be fixed by $\iota$, and an element of even order would have a power of order two. Every nonidentity element therefore has odd order. Take one of order $m$, choose a prime divisor $p$ of $m$, and raise it to the power $m/p$. The result is a pair $(\alpha,\alpha^{-1})$ of odd prime order $p$ with

$$
u\sim v \quad\Longleftrightarrow\quad \alpha(u)\sim\alpha^{-1}(v).
$$

This group-theoretic structure is also described by Bychawski. [Theorem 6.2](https://arxiv.org/html/2406.06267v1#S6) · [Lean construction](MizziConjecture.lean#L1181)

### 2. Find an odd cycle of orbits

Each orbit of $\alpha$ has size $1$ or $p$. In a size-$p$ orbit choose an origin $u$ and label its vertices $u_i=\alpha^i(u)$, with indices modulo $p$. Moving one endpoint of an edge forward and the other backward preserves adjacency. Repeating the move reaches every pair with the same index sum. Thus, for a given pair of orbits and origins, adjacency depends only on the sum of the two indices.

Two consequences explain how to pass to the orbits. Within a single orbit, an edge $u_i u_j$ would give a loop at $u_t$ for $2t=i+j$ modulo $p$. Such a $t$ exists because $p$ is odd, so each size-$p$ orbit is independent. Also, any fixed vertex adjacent to one point of an orbit is adjacent to every point of that orbit.

Let $Q$ have the size-$p$ orbits as its vertices, with an edge between two orbits whenever an edge of $G$ joins them. If $Q$ had a proper two-coloring, rotate every orbit of one color forward by one step and every orbit of the other color backward by one. Leave each fixed vertex in place. Every edge between two moved orbits retains its index sum. Edges incident to fixed vertices are preserved by the preceding paragraph. Reversing all the rotations also preserves edges, so this permutation is an automorphism of $G$. It moves a vertex because $\alpha$ has order $p$, contradicting asymmetry.

Hence $Q$ is nonbipartite. Take a shortest odd closed walk in $Q$. A repetition before the walk closes would split it into two shorter closed walks, one of odd length. Thus the chosen walk is a simple cycle of odd length $k\ge 3$. Denote its successive orbits by $O_0,\ldots,O_{k-1}$ and set $O_k=O_0$. [Quotient argument](MizziConjecture.lean#L1962) · [Odd-cycle lemma](MizziConjecture.lean#L1331)

### 3. Lift one lap and two laps

For each edge $O_rO_{r+1}$ of the chosen cycle, select a single edge of $G$ above it and call its index sum $c_r$. The sum rule gives a whole matching above this edge of $Q$. Starting at index $x$ in $O_r$, follow the matching to index $c_r-x$ in $O_{r+1}$. Use the same origin for $O_0$ at the start and end of a lap.

Each step reverses the sign of the starting index. After the odd number $k$ of steps, the return map on $O_0$ is $f(x)=d-x$ for some $d$ modulo $p$. It has a unique fixed point $x_*$, given by $2x_*=d$, and interchanges $x_*+1$ and $x_*-1$. The fixed point closes after one lap. Starting at $x_*+1$, the same matchings close after two laps.

The three starting indices are distinct since $p\ge3$. Each matching is a bijection, so the three paths still occupy distinct vertices when they reach any particular orbit $O_r$. Different positions $r$ on the quotient cycle belong to different orbits. Thus the one-lap path is a simple $k$-cycle, the two-lap path is a simple $2k$-cycle, and they share no vertex. [Lean lifting lemma](MizziConjecture.lean#L1484) · [Definition of disjointness](MizziConjecture.lean#L505)

**A further consequence in the written proof.** The $k$-cycle can be chosen chordless. A chord of the shortest odd cycle in $Q$ would split it into two shorter cycles, one odd. The lifted $k$-cycle visits each orbit just once, so any chord in its lift would project to a chord in $Q$. The Lean theorem formalizes the vertex-disjoint cycle pair.

## A 12-vertex example

The source also constructs a connected, asymmetric, unstable graph on 12 vertices. Here three size-three orbits form a triangle in $Q$. Choose the matching with index sum zero on each edge. Each row follows those matchings once around the triangle and shows the actual vertex labels.

| Start | Second orbit | Third orbit | Return |
|---:|---:|---:|---:|
| 0 | 3 | 6 | 0 |
| 1 | 5 | 7 | 2 |
| 2 | 4 | 8 | 1 |

The first row gives the triangle $0,3,6,0$. Joining the last two rows gives the disjoint hexagon $1,5,7,2,4,8,1$. Twelve is the known minimum order for a connected unstable asymmetric graph. [Graph definition](MizziConjecture.lean#L2187) · [Formal existence proof](MizziConjecture.lean#L2545) · [Lauri, Mizzi and Scapellato on the minimum order](https://www.um.edu.mt/library/oar/handle/123456789/111414)

## How the proof was produced

The project began with a request for an AI agent to choose an open mathematical problem, attempt a solution, and formalize it in Lean. The agent selected the conjecture and produced the initial argument and Lean proof. A second AI assistant checked the statement against the cited paper, reviewed and reorganized the proof, and ran Lean on the source. Independent mathematical review, including references to earlier proofs of the cycle-pair result, is welcome.
