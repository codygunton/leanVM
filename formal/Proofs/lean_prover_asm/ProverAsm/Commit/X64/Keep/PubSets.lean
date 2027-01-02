module

public import ProverAsm.Commit.X64.Keep.PubClaim
import ProverAsm.Heavy

/-!
# The access sets of the first two segments of a sink call

`SinkCodeSteps` asks for the access sets `Rd` and `Wr` of a call's segments as functions of the call and of the model's
state, not of the machine's state. `callRd` and `callWr` read the machine's state only for the call's registers and for
the closure's environment word. That word holds `P.hdr` during the dispatch.

- `claimRd`, `claimWr`: `callRd` and `callWr` with the two addresses written out. `callWr_at`, `callRd_at`: they are the
  same sets. `SinkAt0.env`, `SinkAt0.sets`: so they are at boundary `0`.
- `sinkRd`, `sinkWr`: the sets of the boundaries `0` and `1`. The sets of the later boundaries are a parameter.
- `sinkL`: the words that the claims access by atomic instructions. They are the flags, once allocated, and the words
  `C`, a parameter. The counters are at fixed addresses, so they can be `C`.

Not here: the fields `excl` and `atomicOnly`, and the later boundaries.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## The sets of a call -/

/-- **What a call entered at `m` writes up to its claim**: its stack and the `OnceLock` of the builder. It is `callWr`
with the builder's address. -/
def claimWr (Ss : Nat) (P : Place) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m Ss q ∨ InRange (off P.hdr 288) 24 q

/-- **What it reads up to its claim**: what it writes, the closure's environment word, the builder's header, the GOT
slots of `memcpy` and `calloc`, and the closure's `call_mut` slot. It is `callRd` with the addresses. -/
def claimRd [Kraken.Labels] (Ss : Nat) (P : Place) (m : MachineData) (q : BitVec 64) : Prop :=
  claimWr Ss P m q ∨
    (scratchRet m Ss q ∨ InRange P.env 8 q ∨ InRange P.hdr 328 q ∨
      InRange (gotAddr "memcpy") 8 q) ∨
    InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q

section
variable {Ss : Nat} {P : Place} {m m' : MachineData}

/-- **`callWr` at a state `m'` with the call's stack**, its environment word in place. -/
theorem callWr_at (hs : ∀ q, scratchRet m' Ss q = scratchRet m Ss q) (hr : reg m' .rdi = P.env)
    (hw : word m'.dmem P.env = P.hdr) (q : BitVec 64) :
    callWr Ss m' q ↔ claimWr Ss P m q := by
  unfold callWr claimWr
  rw [hs, hr, hw]

/-- **`callRd` at a state `m'` with the call's stack**, its environment word in place. -/
theorem callRd_at [Host] (hs : ∀ q, scratchRet m' Ss q = scratchRet m Ss q)
    (hr : reg m' .rdi = P.env) (hw : word m'.dmem P.env = P.hdr) (q : BitVec 64) :
    callRd Ss m' q ↔ claimRd Ss P m q := by
  have hW := callWr_at hs hr hw q
  unfold callRd claimRd prefixRd
  rw [hW, hs, hr, hw]

end

section
variable [Host] {rt : Runtime} {S Ss : Nat} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The closure's environment at boundary `0`**: RDI is `P.env`, and in the memory now the word there is the
builder's address. The word is one of the job's read bytes, so the sink's invariant gives it. -/
theorem SinkAt0.env {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss P cx a w c i m st s)
    (h : P.Ok) (hRI : P.Image)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) :
    reg st.data .rdi = P.env ∧ word st.data.dmem P.env = P.hdr := by
  obtain ⟨σ, hpre⟩ := h0.callPre h hfa
  obtain ⟨-, hrdi, -, -, -, -, -, -, -, -, -, -, -, hHl, -⟩ := id hpre
  have hI := claimImage_of_readP hRI
    (sinkCallPre_sub (readHeap_sub) hpre)
    fun r hr ↦ hHl r (List.mem_append_right _ hr)
  exact ⟨hrdi, hI.env⟩

/-- **The sets at boundary `0`** are `claimRd` and `claimWr` of the call's entry `m`. -/
theorem SinkAt0.sets {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss P cx a w c i m st s)
    (h : P.Ok) (hRI : P.Image)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) (q : BitVec 64) :
    (callRd Ss st.data q ↔ claimRd Ss P m q) ∧ (callWr Ss st.data q ↔ claimWr Ss P m q) := by
  obtain ⟨hr, hw⟩ := h0.env h hRI hfa
  have hs : ∀ q, scratchRet st.data Ss q = scratchRet m Ss q :=
    fun q ↦ (congrArg (fun x ↦ scratchRet x Ss q) h0.data).trans rfl
  exact ⟨callRd_at hs hr hw q, callWr_at hs hr hw q⟩

end

/-! ## The sets of the segments -/

/-- An access set of `SinkCodeSteps`: of the claim, the block, the runtime state and the data at the call's entry, the
boundary and the model's state. -/
abbrev SegSet : Type :=
  Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → MLoc) → BitVec 64 → Prop

/-- **`Rd`**: `claimRd` at the boundaries `0` and `1`, and `later` after them. -/
def sinkRd [Host] (Ss : Nat) (P : Place) (later : SegSet) : SegSet
  | _, _, _, m, 0, _, q => claimRd Ss P m q
  | _, _, _, m, 1, _, q => claimRd Ss P m q
  | c, i, σ, m, b + 2, s, q => later c i σ m (b + 2) s q

/-- **`Wr`**: `claimWr` at boundary `0`, the call's stack at boundary `1`, and `later` after them. -/
def sinkWr (Ss : Nat) (P : Place) (later : SegSet) : SegSet
  | _, _, _, m, 0, _, q => claimWr Ss P m q
  | _, _, _, m, 1, _, q => scratchRet m Ss q
  | c, i, σ, m, b + 2, s, q => later c i σ m (b + 2) s q

/-- **`L`**: each flag of the block that memory names, and the words `C`. The heap `merkleHeap` is empty until the flags
are allocated. -/
def sinkL (P : Place) (C : List (BitVec 64 × Nat)) (d : DataMem) : List (BitVec 64 × Nat) :=
  ((merkleHeap P.hdr d).flatMap fun b ↦ (List.range b.2).map fun t ↦ (b.1 + BitVec.ofNat 64 t, 1)) ++ C

/-- `sinkL` holds the word of each flag, once allocated. -/
theorem sinkL_flag {P : Place} {C : List (BitVec 64 × Nat)} (d : DataMem) (ho : OnceDone P.hdr d)
    (t : Nat) (ht : t < flagsLen P.hdr d) :
    (flagsPtr P.hdr d + BitVec.ofNat 64 t, 1) ∈ sinkL P C d :=
  List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_, mem_merkleHeap ho, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩)

/-- `sinkL` is aligned in each memory if `C` is: a flag is one byte. -/
theorem sinkL_aligned {P : Place} {C : List (BitVec 64 × Nat)} (hC : AlignedWords C) (d : DataMem) :
    AlignedWords (sinkL P C d) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨b, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨Or.inl rfl, Nat.mod_one _⟩
  · exact hC x hx

end

#guard_axioms callWr_at
#guard_axioms callRd_at
#guard_axioms SinkAt0.env
#guard_axioms SinkAt0.sets
#guard_axioms sinkL_flag
#guard_axioms sinkL_aligned

end ProverAsm.Commit.X64.Keep
