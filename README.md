# Proof of Written on the Wall II, Conjecture 418b

**Author:** Ryan Bethencourt  
**Framework:** Lean 4 + Mathlib4 & Open Recursive Self-Improvement (Open RSI)  
**Target Problem:** [Written on the Wall II, Conjecture 418b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) / [`FormalConjectures.WrittenOnTheWallII.GraphConjecture418b`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture418b.lean)

## Theorem

For every finite simple connected graph $G = (V, E)$ on $n > 3$ vertices:

$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \, p(G)$$

where:
- $i(G)$ is the **independent domination number** (minimum cardinality of a maximal independent set of $G$),
- $\alpha(H)$ is the **independence number** of $H$,
- $A = \{v \in V : \deg_G(v) = \delta(G)\}$ is the set of **minimum-degree vertices**,
- $N(A) = \{v \in V : \exists u \in A,\; uv \in E\}$ is the **open neighbourhood** of $A$,
- $|E(G[N(A)])|$ is the number of edges with both endpoints in $N(A)$, and
- $p(G)$ is the **path covering number** (minimum number of vertex-disjoint paths covering $V$).

## Repository Structure

- [`Challenge.lean`](Challenge.lean) — Minimal, human-auditable statement surface (`WOWII418b.conjecture418b`).
- [`Solution.lean`](Solution.lean) — Connects `WOWII418b.conjecture418b` to its kernel-verified proof.
- [`WOWII418b/Defs.lean`](WOWII418b/Defs.lean) — Exact Mathlib4 definitions matching Google DeepMind's `FormalConjecturesForMathlib`.
- [`WOWII418b/Proof.lean`](WOWII418b/Proof.lean) — Complete, zero-`sorry`, zero-warning Lean 4 proof.
- [`paper/conjecture418b.tex`](paper/conjecture418b.tex) & [`paper/conjecture418b.md`](paper/conjecture418b.md) — Short mathematical paper presenting the proof, tightness examples, and Open RSI + Lean 4 methodology.
- [`comparator.json`](comparator.json) & [`formalization.yaml`](formalization.yaml) — Palomar Registry metadata and Comparator configuration (ready for submission at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/)).

## Verification

```bash
# Check Lean source headers & line limits
python3 scripts/check-lean-sources.py

# Validate formalization.yaml metadata
ruby scripts/validate-formalization.rb

# Fetch Mathlib cache and build
lake exe cache get
lake build

# Verify axioms (should print only [propext, Classical.choice, Quot.sound])
lake env lean --stdin <<'EOF'
import Solution
#print axioms WOWII418b.conjecture418b
EOF

# Run Palomar Comparator (on Linux with bwrap)
./scripts/verify-comparator.sh
```

## Proof Idea (3-Step Summary)

1. Partition $N(A)$ into two disjoint subsets: $B = N(A) \setminus A$ and $A_1 = \{a \in A : \exists a' \in A,\; aa' \in E\}$. Their internal edges are disjoint subsets of $E(G[N(A)])$, so $|E(G[B])| + |E(G[A_1])| \le |E(G[N(A)])|$.
2. Build an explicit maximal independent set $I$ of $G$ in three nested stages:
   - Take a maximal independent set $J$ of $G[B]$, letting $C = B \setminus J$; each $u \in C$ has a distinct edge to $J$ inside $B$, so $|C| \le |E(G[B])|$.
   - Extend $J$ to a maximal independent set $I_1$ of $G[V \setminus A]$; then $|I_1| \le \alpha(G[V \setminus A])$.
   - Extend $I_1$ to a maximal independent set $I$ of $G$. Every vertex in $I \setminus I_1$ lies in $A$, splitting into $I_{A_0} \subseteq A \setminus A_1$ and $I_{A_1} \subseteq A_1$.
3. Bound the two extra sets using any minimum path cover $\mathcal{P}$ ($|\mathcal{P}| = p(G) \ge 1$):
   - Every $a \in I_{A_1}$ has a neighbor in $A_1 \setminus I_{A_1}$, yielding $|I_{A_1}| \le |E(G[A_1])| \le |E(G[A_1])|\, p(G)$.
   - Every neighbor of every $a \in I_{A_0}$ lies in $C$. When $\delta(G) = 1$, each $u \in C$ has at most $p(G)$ adjacent leaves (using an endpoint argument and a witness $w \in J$), giving $|I_{A_0}| \le |C|\, p(G)$. When $\delta(G) \ge 2$, $|C| \ge 2$; on every path $P \in \mathcal{P}$, $|P \cap I_{A_0}| \le |P \cap C| + 1$ (and $|P \cap I_{A_0}| \le |P \cap C|$ if $P$ contains a vertex $w \in J$ outside $I_{A_0} \cup C$), giving $|I_{A_0}| \le |C|\, p(G)$ in both $p(G) = 1$ and $p(G) \ge 2$.

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
