module

public import ProverAsm.Contract.Whir.RecCut

/-!
# The cuts inside the weight of the next level

From the opened rows of level `i` (`AtOpened`, 4367) to the start of level `i + 1` (`AtLevel`, 2246) the recursive prover folds each row, expands the queries into a table and adds it to the weight. Every
path passes two more directives, and here are the states there:

| Cut | Directive | State |
|---|---|---|
| the rows are folded, the kind of the expansion is chosen next | 4641 | `AtFolded` |
| the queries' table is there, by either expansion | 6264, `_993` | `AtInduced` |

Between them one of two arms runs: the sparse one from 4652 (jobs at 4990 and 6831) and the dense one from 4697 (jobs at 5972 and 6144). The folded values and their weighted sum are in memory at both cuts.
Nothing later sends or stores them, so the states say only that the values' buffer is held.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Model.Whir.Recursive (LevelState)

section
variable [Kraken.Labels]

/-- The buffers of the opened rows and of their folded values: the values' capacity is in word 80 and their address in word 176, the rows' in 192 and 224. -/
def foldedBufs (m0 m : MachineData) : List (BitVec 64) := frBuf m0 80 176 m ++ frBuf m0 192 224 m

/-- The buffers that both cuts hold besides the level's tables and the transcript's. -/
def weightBufs (m0 : MachineData) (i : Nat) (m : MachineData) : List (BitVec 64) :=
  (if i = 0 then [] else laterBufs m0 1680 m) ++ freshBufs m0 m ++ queryBufs m0 m ++ foldedBufs m0 m

/-- **The table of the queries**: entry `j` is the sum over the queries `q` of the power of `λ` for `q` times the basis function `j` at `q`. -/
def inducedTable (s : LevelState) (qs : List Nat) (lam : E) : Array E := queryTableA s.mu qs (powers lam qs.length)

section
variable (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat))
  (i : Nat) (level next : Whir.Level) (before s : LevelState) (z : List E) (qs : List Nat) (lam : E) (m : MachineData)

/-- **What the two cuts share**, with the buffers `more` of the cut's own. The `tracing` span at 1504 is of no subscriber. -/
structure WeightBase (more : List (BitVec 64)) : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (weightBufs m0 i m ++ more) i s m
  queried : QueriedHeld own m0 s z qs lam next m
  freshRows : NewRows m0 s next m
  noMsg : NoVec m0 448 664 560 m
  span : FrWord m0 1504 2 m ∧ FrWord m0 1536 0 m

/-- **Directive 4641, the rows are folded.** R10 is the rows of the opened commitment's codeword, R14 the number of the powers, R12 and R13 the constants `2 ^ 63` and `1`, RDI a scratch place of the frame. The
frame has the addresses of the queries and of the powers once more, and the queries' number. -/
structure AtFolded : Prop extends WeightBase rt S σ T pool wp tb cell sc a m0 σ' own i next s z qs lam m [] where
  opened : i ≠ 0 → RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  sizes : RecSizes m0 i level s m
  domain : (reg m .r10).toNat = 2 ^ (s.mu + level.logInvRate)
  powersLen : (reg m .r14).toNat = qs.length
  min : reg m .r12 = BitVec.ofNat 64 (2 ^ 63)
  one : reg m .r13 = 1
  rdi : reg m .rdi = fr m0 336
  count : FrWord m0 168 qs.length m
  queriesPtr : FrWord m0 200 (wordOf m.dmem (fr m0 1864) 8) m
  powersPtr : FrWord m0 40 (wordOf m.dmem (fr m0 2160) 8) m

/-- **Directive 6264, block `_993`: the table of the queries is there**, at R12, in a held buffer; frame word 848 is its length and its capacity. The
arms use the words 72, 656 and 720 for their own numbers, so of the opened commitment (`later`) and of the sizes (`left`: the scalars of the folded polynomial, their logarithm, the next level's number) only the
rest is there. -/
structure AtInduced : Prop extends WeightBase rt S σ T pool wp tb cell sc a m0 σ' own i next s z qs lam m [reg m .r12] where
  later : i ≠ 0 → ∃ b, CommitmentHeld own (fr m0 1680) b before.p (before.mu - level.fold) level m
  left : FrWord m0 88 (2 ^ s.mu) m ∧ FrWord m0 160 s.mu m ∧ FrWord m0 2576 (i + 1) m
  table : EsAt m.dmem (reg m .r12) (inducedTable s qs lam).toList
  held : Held own (reg m .r12) (24 * 2 ^ s.mu)
  size : FrWord m0 848 (2 ^ s.mu) m

/-- The buffers that the end of a level frees, in the order of the code: the powers that scale the two weights, the out-of-domain point's table, the queries' table, the opened commitment (`1752`, `1776`, `1728`,
`1800`; in level `0` it is gone), the folded values, the opened rows, the powers of `λ`, the queries. -/
def usedBufs (m0 : MachineData) (i : Nat) (m : MachineData) : List (BitVec 64) :=
  frBuf m0 136 144 m ++ (frBuf m0 3136 3144 m ++ (frBuf m0 3184 3192 m ++ ((if i = 0 then [] else frBuf m0 1752 1760 m ++ (frBuf m0 1776 1784 m ++ (frBuf m0 1728 1736 m ++ frBuf m0 1800 1808 m))) ++
    (frBuf m0 80 176 m ++ (frBuf m0 192 224 m ++ (frBuf m0 2152 2160 m ++ frBuf m0 1856 1864 m))))))

/-- **Directive 6511, the weights are glued**: `s` is the state with which level `i + 1` starts. All buffers that the level made besides the next commitment are freed next. -/
structure AtGlued : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (usedBufs m0 i m ++ laterBufs m0 2688 m) i s m
  tag : i ≠ 0 → wordOf m.dmem (fr m0 1680) 8 < 2
  fresh : ∃ b, CommitmentHeld own (fr m0 2688) b s.p (s.mu - next.fold) next m
  freshRows : NewRows m0 s next m
  noMsg : NoVec m0 448 664 560 m
  left : FrWord m0 88 (2 ^ s.mu) m ∧ FrWord m0 2576 (i + 1) m

end
end

end ProverAsm.Contract.Whir

end
