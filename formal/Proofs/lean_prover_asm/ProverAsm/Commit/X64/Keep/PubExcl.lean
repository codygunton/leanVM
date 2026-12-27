module

public import ProverAsm.Commit.X64.Keep.PubSets
import ProverAsm.Heavy

/-!
# A sink call at the boundaries `0` and `1` as one predicate

- `segAt`: `SinkAt0` at boundary `0`, `SinkAt1` at boundary `1`, and a parameter after them.
- `claimRd_cases`: a byte that the call reads up to its claim is of its stack, the builder's header, the job's read
bytes, or a GOT slot of the runtime's.
- `segAt_entry`: a call at boundary `0` or `1` has the facts of boundary `0` in the memory now.

A byte that is not data memory at the start and is in none of the regions that `keepArena` names is in `keepArena`. A
legal stack of a worker can be of such bytes, and two workers can have the same place (`Placed`). So `excl` needs the
writer's stack off the flags' block of the model's memory (`Keep/PubOff.lean`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## The boundaries -/

/-- **`At`** at the boundaries `0` and `1`, and `later` after them. -/
def segAt [Host] (rt : Runtime) (Ss Sc : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat)
    (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat)
    (later : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → MLoc) → Prop) :
    Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → MLoc) → Prop
  | c, i, _, m, 0, st, s => SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s
  | c, i, _, m, 1, st, s => SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s
  | c, i, σ, m, b + 2, st, s => later c i σ m (b + 2) st s

/-- **The bytes of a call's sets**: its stack, the builder's header, the job's read bytes, or a GOT slot of the
runtime's. -/
theorem claimRd_cases [Kraken.Labels] {Ss : Nat} {m0 m : MachineData} {q : BitVec 64} (hq : claimRd Ss m0 m q) :
    scratchRet m Ss q ∨ Hdr (frameAt m0 1344) q ∨ q ∈ readAddrs m0 ∨
      ∃ l ∈ runtimeSyms, ∃ j < 8, q = gotAddr l + BitVec.ofNat 64 j := by
  rcases hq with (hq | hq) | (hq | hq | hq | hq) | hq | hq
  · exact Or.inl hq
  · exact Or.inr (Or.inl (hdr_of_sub (o := mbFlagsPtr) (n := 24) (by decide) hq))
  · exact Or.inl hq
  · exact Or.inr (Or.inr (Or.inl (mem_readAddrs (r := (frameAt m0 296, 8))
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) hq)))
  · exact Or.inr (Or.inl ⟨_, hq, eq_add_of_inRange hq⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨"memcpy", by decide, _, hq, eq_add_of_inRange hq⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_readAddrs (r := claimOnceSlot)
      (List.mem_append_right _ List.mem_cons_self) hq)))
  · exact Or.inr (Or.inr (Or.inr ⟨"calloc", by decide, _, hq, eq_add_of_inRange hq⟩))

section
variable [Host] {rt : Runtime} {S Ss Sc : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki w : Nat}
  {later : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → MLoc) → Prop}

/-- **A call at boundary `0` or `1` has the facts of boundary `0`** for its entry taken in the memory now. -/
theorem segAt_entry {c : Claim} {i : Nat} {σ : RtState} {m : MachineData} {b : Nat} (hb : b < 2) {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (h : segAt rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w later c i σ m b st s) :
    SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := st.data.dmem }
      ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ s := by
  match b, hb, h with
  | 0, _, h =>
    have h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s := h
    exact h0.here
  | 1, _, h =>
    rcases h with ⟨h0, -⟩ | hs
    · exact h0.here
    · exact hs.entry

end

end

#guard_axioms claimRd_cases
#guard_axioms segAt_entry

end ProverAsm.Commit.X64.Keep
