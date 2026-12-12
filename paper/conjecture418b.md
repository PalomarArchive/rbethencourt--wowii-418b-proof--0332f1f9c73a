# A Proof of Written on the Wall II Conjecture 418b on Independent Domination, Minimum-Degree Neighborhoods, and Path Covers

**Ryan Bethencourt**  
December 12, 2026

## Abstract

We prove Conjecture 418b from Ermelinda DeLaViña's *Written on the Wall II* (Graffiti.pc) collection: for every finite simple connected graph $G = (V, E)$ on $n > 3$ vertices,

$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \, p(G),$$

where $i(G)$ is the independent domination number, $\alpha(H)$ is the independence number of $H$, $A$ is the set of vertices of minimum degree, $N(A)$ is the open neighborhood of $A$, and $p(G)$ is the path covering number of $G$. The proof is completely elementary, constructive, and sharp. We also report a complete, zero-`sorry` Lean 4 formalization using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), discovered and verified via a local Open Recursive Self-Improvement (Open RSI) + Lean 4 workflow.

---

## 1. Theorem Statement

Let $G = (V, E)$ be a finite simple connected graph on $n > 3$ vertices. Let:
- $A = \{v \in V : \deg_G(v) = \delta(G)\}$ be the set of minimum-degree vertices;
- $N(A) = \{v \in V : \exists u \in A,\; uv \in E\}$ be the open neighborhood of $A$;
- $i(G)$ be the minimum cardinality of an independent dominating set (equivalently, a maximal independent set) of $G$;
- $\alpha(H)$ be the independence number of an induced subgraph $H$;
- $p(G)$ be the minimum number of vertex-disjoint paths covering $V$.

**Theorem (Written on the Wall II, Conjecture 418b).**
$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \, p(G).$$

---

## 2. Preliminary Lemmas

**Lemma 1 (Disjoint-neighbor edge injection).** If $U, W \subseteq S$ are disjoint and every $u \in U$ has a neighbor in $W$, then $|U| \le |E(G[S])|$.
*Proof.* Map each $u \in U$ to $\{u, f(u)\}$ for a chosen neighbor $f(u) \in W$. Since $U \cap W = \emptyset$, this map is injective into $E(G[S])$. $\square$

**Lemma 2 (Leaves at a single vertex vs. path cover).** Let $u \in V$, let $L \subseteq V$ satisfy $N_G(a) = \{u\}$ for all $a \in L$, and suppose there exists $w \in V \setminus (\{u\} \cup L)$. Then $|L| \le |\mathcal{P}|$ for every path cover $\mathcal{P}$ of $G$.
*Proof.* Let $P_u \in \mathcal{P}$ be the path covering $u$, with endpoints $x, y$. Every $a \in L \setminus V(P_u)$ has its sole neighbor $u \notin V(P_a)$, so $V(P_a) = \{a\}$ gives $|L \setminus V(P_u)|$ distinct singleton paths in $\mathcal{P} \setminus \{P_u\}$. Every $a \in L \cap V(P_u)$ has degree $1$, so it cannot be an internal vertex of $P_u$, forcing $L \cap V(P_u) \subseteq \{x, y\}$. If $|L \cap V(P_u)| \le 1$, then $|\mathcal{P}| \ge 1 + (|L| - 1) = |L|$. If $|L \cap V(P_u)| = 2$, then $x, y \in L$ both have unique neighbor $u$, forcing $V(P_u) = \{x, u, y\}$; the path $P_w \in \mathcal{P}$ covering $w \notin \{u\} \cup L$ is distinct from $P_u$ and from all singletons $\{a\}$ ($a \in L \setminus V(P_u)$), giving $|\mathcal{P}| \ge 2 + (|L| - 2) = |L|$. $\square$

**Lemma 3 (Path alternation).** Let $I, C \subseteq V$ be disjoint sets such that every neighbor in $G$ of every vertex in $I$ lies in $C$. For every simple path $P$ in $G$:
1. $|V(P) \cap I| \le |V(P) \cap C| + 1$.
2. If $V(P)$ contains a vertex $w \notin I \cup C$, then $|V(P) \cap I| \le |V(P) \cap C|$.

*Proof.* Direct structural induction on the path $P = (v_0, \dots, v_\ell)$: whenever $v_0 \in I$, necessarily $v_1 \in C$, pairing $v_0 \in I$ with $v_1 \in C$; when $w \notin I \cup C$ is present, any prefix vertex in $C$ or outside $I \cup C$ absorbs the $+1$ slack. $\square$

---

## 3. Proof of Theorem

Since $G$ is connected and $n > 3$, $\delta(G) \ge 1$. Partition $A$ into $A_1 = \{a \in A : \exists a' \in A,\; aa' \in E\}$ and $A_0 = A \setminus A_1$, and let $B = N(A) \setminus A$. Since $B$ and $A_1$ are disjoint subsets of $N(A)$,
$$|E(G[B])| + |E(G[A_1])| \le |E(G[N(A)])|.$$

Construct a maximal independent set $I$ of $G$ in three nested stages:
1. Choose a maximal independent set $J$ of $G[B]$ and set $C = B \setminus J$. By Lemma 1, $|C| \le |E(G[B])|$.
2. Extend $J$ to a maximal independent set $I_1$ of $G[V \setminus A]$; then $|I_1| \le \alpha(G[V \setminus A])$.
3. Extend $I_1$ to a maximal independent set $I$ of $G$. Then $I \setminus I_1 \subseteq A$, splitting into $I_{A_0} = (I \setminus I_1) \cap A_0$ and $I_{A_1} = (I \setminus I_1) \cap A_1$, with $i(G) \le |I| = |I_1| + |I_{A_0}| + |I_{A_1}|$.

Let $\mathcal{P}$ be a minimum path cover ($|\mathcal{P}| = p(G) \ge 1$).
- **Bound on $I_{A_1}$:** Every $a \in I_{A_1}$ has a neighbor in $A_1 \setminus I_{A_1}$. By Lemma 1, $|I_{A_1}| \le |E(G[A_1])| \le |E(G[A_1])|\, p(G)$.
- **Bound on $I_{A_0}$:** Every neighbor of every $a \in I_{A_0}$ lies in $C$. If $I_{A_0} = \emptyset$, trivially $|I_{A_0}| = 0 \le |C|\, p(G)$. Otherwise:
  - If $\delta(G) = 1$, partition $I_{A_0}$ by each leaf's unique neighbor $u \in C$; each $u \in C$ has a neighbor $w \in J \subseteq V \setminus (\{u\} \cup L_u)$, so Lemma 2 gives $|L_u| \le p(G)$, hence $|I_{A_0}| \le |C|\, p(G)$.
  - If $\delta(G) \ge 2$, any $a_0 \in I_{A_0}$ forces $|C| \ge 2$. If $p(G) = 1$, a witness $w \in J$ on the Hamiltonian path gives $|I_{A_0}| \le |C|$ by Lemma 3(2). If $p(G) \ge 2$, summing Lemma 3(1) over $\mathcal{P}$ gives $|I_{A_0}| \le |C| + p(G) \le |C|\, p(G)$.
  Hence $|I_{A_0}| \le |C|\, p(G) \le |E(G[B])|\, p(G)$.

Summing all bounds yields
$$i(G) \le \alpha(G[V \setminus A]) + (|E(G[B])| + |E(G[A_1])|)\, p(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])|\, p(G). \qquad \square$$

---

## 4. Formal Verification & Open RSI Methodology

- **Formalized in Lean 4 + Mathlib4** (`WOWII418b/Proof.lean`, `Challenge.lean`, `Solution.lean`): 0 `sorry`, 0 warnings, axioms `[propext, Classical.choice, Quot.sound]`.
- **Discovered via Open RSI + Lean 4** locally on Apple Silicon (M5 Max): literature triage, adversarial simulated-annealing verification, constructive lemma testing across 2,100+ graphs, and Lean 4 kernel synthesis.
