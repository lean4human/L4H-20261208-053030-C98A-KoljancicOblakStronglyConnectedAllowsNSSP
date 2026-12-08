# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Koljančić–Oblak Problem 2.9 (second question) on minimum arcs in strongly connected digraphs allowing the nonsymmetric strong spectral property

## Original statement

    For each positive integer $n$, consider the strongly connected directed graphs on $n$ vertices. The arcs form a set of ordered pairs of vertices. Loops are permitted and counted as arcs. Strong connectivity means that a directed path goes from each vertex to every other vertex.
    
    A real matrix $A=(a_{ij})$ realizes such a graph if $a_{ij}\ne 0$ exactly when $i\to j$ is an arc. Say that $A$ has the nonsymmetric strong spectral property (nSSP) if the only real matrix $X=(x_{ij})$ satisfying both
    $$a_{ij}x_{ij}=0\quad\text{for every }i,j,\qquad AX^{\mathsf T}=X^{\mathsf T}A$$
    is $X=0$. The graph allows the nSSP if at least one real matrix realizing it has this property.
    
    Is the minimum arc count among these strongly connected graphs that allow the nSSP equal to $2n-1$ for every $n$? The assertion asks for the lower bound for every eligible graph and a graph attaining it at each order.

## Source or original work

    Sara Koljančić and Polona Oblak, Combinatorial aspects of the nonsymmetric strong spectral property for graphs, arXiv:2604.21552v1 (2026), DOI 10.48550/arXiv.2604.21552. §2, Problem 2.9, second question (allows), preprint p. 10. Definitions 1.1 and 1.3 and §1.3. The arXiv preprint is licensed CC BY-SA 4.0.

## Definitions and assumptions

    The order n is positive. The digraph is strongly connected and may have loops. Arcs are ordered pairs with no multiplicity. All matrices are real and a realization has precisely the specified nonzero support.
