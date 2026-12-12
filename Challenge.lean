module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Advertised Statement: Written on the Wall II, Conjecture 418b

For every finite simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \, p(G),$$
where $i(G)$ is the independent domination number, $\alpha(H)$ is the independence number of $H$,
$A$ is the set of vertices of minimum degree, $N(A)$ is the open neighbourhood of $A$,
and $p(G)$ is the path covering number of $G$.

*Source:* E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 418b),
and Google DeepMind `formal-conjectures` (`FormalConjectures.WrittenOnTheWallII.GraphConjecture418b`).
-/

@[expose] public section

namespace WOWII418b

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in `D`
or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent dominating set is an independent dominating set of cardinality `n`. -/
@[mk_iff]
structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : IsDominating G D
  card_eq : D.card = n

/-- The independent domination number `i(G)`: minimum size of an independent dominating set. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-- Edges of `G` whose two endpoints both lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- A family of vertex-disjoint paths covering all vertices of `G`. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- The path covering number `p(G)`: minimum cardinality of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf {k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P}

theorem conjecture418b
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    WOWII418b.indepDominationNumber G ≤
      (G.induce (↑Aᶜ : Set α)).indepNum +
        (WOWII418b.internalEdges G (N A)).card * WOWII418b.pathCoverNumber G := by
  sorry

end WOWII418b
