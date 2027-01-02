module

public import ProverX64V3Clmul.Whir.LigeroOpen.Rows
public import ProverX64V3Clmul.Whir.LigeroOpen.Groups
public import ProverX64V3Clmul.Whir.LigeroOpen.Tree
public import ProverX64V3Clmul.Whir.LigeroOpen.Tokens
import ProverAsm.Heavy

/-!
# `LigeroWitness::open` from the rows' return to the rows' tokens

`walk_done`: from `c27`, where the opened leaves' positions and rows are in their blocks, to `c643`.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has)
open ProverAsm.Statement.Commit (cutOf)
open ProverAsm.Statement.Keccak (LeafHashSpec HashManySpec leafHashStack hashManyStack)
open ProverAsm.Model.Merkle (flatStart)

set_option Elab.async false

public section

local notation "Ev" => Eventually (step1 Host.exe)

/-- **What the code calls after `rows`**, and the stack that each call needs. -/
structure Lib [Host] (rt : Runtime) (S Sm Ss Sk : Nat) : Prop where
  malloc : MallocSpec rt Sm
  memcpy : MemcpySpec rt Sm
  realloc : RustReallocSpec rt Sm
  groups : ProverX64V3Clmul.Whir.Open.GroupsSpec rt Sm
  sort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt Ss
  leaf : LeafHashSpec rt Sk
  many : HashManySpec rt Sk
  room : Sm + 656 ≤ S
  roomS : Ss + 656 ≤ S
  roomK : leafHashStack Sk + 656 ≤ S

/-- **From the rows to the rows' tokens**, the result's buffer aligned to 8 bytes, or a refused allocation. -/
theorem walk_done [Host] {x : Fx} {v : Vw} {k Sm Ss Sk : Nat} {g : Nat → BitVec 64} {st : MachineState} (hp : Placed code k) (hv : Ok' x v) (hT : Tr x v) (hTb : Tabs x) (hl : Lib x.rt x.S Sm Ss Sk)
    (h : HAt x k c27 (blks [v.pos, v.rows]) (F27 v) g st) :
    Ev (fun st' ↦ (∃ ob gp gc lp qb tp ts g', ob.toNat % 8 = 0 ∧ HAt x k c643 (blks (listO tp v.once.length ts :: (toksO ts ++ v.onceO qb :: (v.locs lp ++ osG v ob gp gc)))) (F643 v ob gp gc lp qb tp ts) g' st') ∨ Runtime.AllocAbort st') st := by
  refine (rows_done hp hv hl.malloc hl.room h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨ob, ha, g1, h1⟩ | h1
  swap
  · exact .done _ (.inr h1)
  refine (t184 hv hp hl.groups hl.room h1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨gp, gc, g2, h2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  refine (tree_done hv hp hT hTb hl.malloc hl.leaf hl.many hl.realloc hl.room hl.roomK hl.room h2).bind fun st3 h3 ↦ ?_
  rcases h3 with ⟨lp, g3, h3⟩ | h3
  swap
  · exact .done _ (.inr h3)
  refine (once_done hv hp hT hl.malloc hl.memcpy hl.sort hl.room hl.room hl.roomS h3).bind fun st4 h4 ↦ ?_
  rcases h4 with ⟨qb, g4, h4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  refine (tokens_done hv hp hT hl.malloc hl.room h4).mono fun st5 h5 ↦ ?_
  rcases h5 with ⟨tp, ts, g5, h5⟩ | h5
  · exact .inl ⟨ob, gp, gc, lp, qb, tp, ts, g5, ha, h5⟩
  · exact .inr h5

end

#guard_axioms walk_done

end ProverX64V3Clmul.Whir.LigeroOpen
