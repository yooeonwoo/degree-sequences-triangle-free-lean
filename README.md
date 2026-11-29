# Degree sequences in triangle-free graphs

This Lean 4 project proves four results of Erdős, Fajtlowicz and Staton. The multiplicity of a graph's degree sequence is the largest number of vertices of any one degree. The proof entry point is `import Solution`. [Erdős–Fajtlowicz–Staton, *Discrete Mathematics* 92 (1991), 85–88](https://doi.org/10.1016/0012-365X(91)90269-8)

| Lean declaration | Result |
| --- | --- |
| `SimpleGraph.theorem1` | A connected triangle-free graph of degree multiplicity two is bipartite, has minimum degree one, and its sorted degrees satisfy `d[k+2] = d[k]+1` at every valid index. |
| `SimpleGraph.lemma3` | For each positive `n`, there is a bipartite graph on `8n` vertices with minimum degree `n+1` and multiplicity exactly three. |
| `SimpleGraph.lemma4` | An induced extension raises the degree of one selected vertex by one and preserves all other original degrees. The graph induced by the new vertices has multiplicity three and minimum degree at least twice the original order. |
| `SimpleGraph.theorem2` | Every connected triangle-free graph embeds as an induced subgraph in a finite triangle-free graph of degree multiplicity exactly three. |

## Proofs

For Theorem 1, order the vertices by degree and take the upper half, rounding its size up. The gaps between ranks two positions apart give a lower bound on the difference between the degree sums of the two halves. Counting edges across the cut and applying Mantel's theorem to the upper half forces equality. Consequently the lower half spans no edges, the upper half is a balanced complete bipartite graph, and the degree gaps are all one. Each lower vertex sees only one side of the upper half. This extends the bipartition and bounds the smallest degree. The numerical argument also rules out orders congruent to one modulo four. [Rigidity.lean](DegreeSequencesTriangleFree/Rigidity.lean)

For Lemma 3, the graph consists of eight blocks of size `n`. Its three degree intervals are `n+1,…,2n`, `2n+1,…,3n`, and `3n+1,…,4n`. Each degree occurs three, two, and three times respectively in those intervals. Lemma 4 joins one vertex of a fresh copy to the selected original vertex. [Gadget.lean](DegreeSequencesTriangleFree/Gadget.lean) · [Single.lean](DegreeSequencesTriangleFree/Single.lean)

Theorem 2 assigns distinct target degrees to the old vertices. Each old vertex receives its own set of neighbors from one independent block in the middle degree interval. Each new vertex has at most one old neighbor, so no new triangle appears. The old degrees stay below the entire new degree range. A degree in the lowest interval still occurs three times. [Extension.lean](DegreeSequencesTriangleFree/Extension.lean)

## Verification

Run `lake build` with the pinned Lean toolchain. The challenge contains the four reference statements. The solution imports the independently proved declarations. The local verification transcript records the axiom audit, three kernel checks, source and metadata validation, and the byte comparisons. [Verification transcript](.lake/verification.txt)

The four definitions and four theorem signatures are reproduced from the Apache-2.0 Formal Conjectures project. The graph bipartiteness predicate comes from Mathlib. [Pinned paper module](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Paper/DegreeSequencesTriangleFree.lean) · [Pinned degree definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean)

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca (gpt-6.2-astra)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
