module

public import ProverAsm.Commit.X64.Keep.PubClaim
import ProverAsm.Heavy

/-!
# The access sets of the first two segments of a sink call

`SinkCodeSteps` asks for the access sets `Rd` and `Wr` of a call's segments as functions of the call and of the model's
state, not of the machine's state. `callRd` and `callWr` read the machine's state only for the call's registers and for
the closure's environment word. That word holds `frameAt m0 1344` during the dispatch.

- `claimRd`, `claimWr`: `callRd` and `callWr` with the two addresses written out. `callWr_at`, `callRd_at`: they are the
  same sets. `SinkAt0.env`, `SinkAt0.sets`, `sinkAt1_sets`: so they are at the boundaries `0` and `1`.
- `sinkRd`, `sinkWr`: the sets of the boundaries `0` and `1`. The sets of the later boundaries are a parameter.
- `sinkL`: the words that the claims access by atomic instructions. They are the flags, once allocated, and the words
  `C`, a parameter. The counters are at fixed addresses, so they can be `C`.
- `sinkWr_in`, `sinkSets_keep`: the conclusions of the fields `wrIn` and `keep` at the boundaries `0` and `1`.
- `sinkAt0_segSets`, `sinkAt1_segSets`: the field `seg` at the boundaries `0` and `1` for these sets and words.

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
def claimWr (Ss : Nat) (m0 m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m Ss q ∨ InRange (off (frameAt m0 1344) 288) 24 q

/-- **What it reads up to its claim**: what it writes, the closure's environment word, the builder's header, the GOT
slots of `memcpy` and `calloc`, and the closure's `call_mut` slot. It is `callRd` with the addresses. -/
def claimRd [Kraken.Labels] (Ss : Nat) (m0 m : MachineData) (q : BitVec 64) : Prop :=
  claimWr Ss m0 m q ∨
    (scratchRet m Ss q ∨ InRange (frameAt m0 296) 8 q ∨ InRange (frameAt m0 1344) 328 q ∨
      InRange (gotAddr "memcpy") 8 q) ∨
    InRange claimOnceSlot.1 8 q ∨ InRange (gotAddr "calloc") 8 q

section
variable {Ss : Nat} {m0 m m' : MachineData}

/-- **`callWr` at a state `m'` with the call's stack**, its environment word in place. -/
theorem callWr_at (hs : ∀ q, scratchRet m' Ss q = scratchRet m Ss q) (hr : reg m' .rdi = frameAt m0 296)
    (hw : word m'.dmem (frameAt m0 296) = frameAt m0 1344) (q : BitVec 64) :
    callWr Ss m' q ↔ claimWr Ss m0 m q := by
  unfold callWr claimWr
  rw [hs, hr, hw]

/-- **`callRd` at a state `m'` with the call's stack**, its environment word in place. -/
theorem callRd_at [Kraken.Labels] (hs : ∀ q, scratchRet m' Ss q = scratchRet m Ss q)
    (hr : reg m' .rdi = frameAt m0 296) (hw : word m'.dmem (frameAt m0 296) = frameAt m0 1344) (q : BitVec 64) :
    callRd Ss m' q ↔ claimRd Ss m0 m q := by
  have hW := callWr_at hs hr hw q
  unfold callRd claimRd prefixRd
  rw [hW, hs, hr, hw]

end

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The closure's environment at boundary `0`**: RDI is `frameAt m0 296`, and in the memory now the word there is the
builder's address. The word is one of the job's read bytes, so the sink's invariant gives it. -/
theorem SinkAt0.env {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) :
    reg st.data .rdi = frameAt m0 296 ∧ word st.data.dmem (frameAt m0 296) = frameAt m0 1344 := by
  obtain ⟨σ, hpre⟩ := h0.callPre h hS hps hfa
  obtain ⟨-, hrdi, -, -, -, -, -, -, -, -, -, -, -, hHl, -⟩ := id hpre
  have hI := claimImage_of_readP h hRI
    (sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre)
    fun r hr ↦ hHl r (List.mem_append_right _ hr)
  exact ⟨hrdi, hI.env⟩

/-- **The sets at boundary `0`** are `claimRd` and `claimWr` of the call's entry `m`. -/
theorem SinkAt0.sets {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) (q : BitVec 64) :
    (callRd Ss st.data q ↔ claimRd Ss m0 m q) ∧ (callWr Ss st.data q ↔ claimWr Ss m0 m q) := by
  obtain ⟨hr, hw⟩ := h0.env h hS hRI hps hfa
  have hs : ∀ q, scratchRet st.data Ss q = scratchRet m Ss q :=
    fun q ↦ (congrArg (fun x ↦ scratchRet x Ss q) h0.data).trans rfl
  exact ⟨callRd_at hs hr hw q, callWr_at hs hr hw q⟩

/-- **The sets at boundary `1`**, read at the call's entry in the memory now, for a warm and for a cold call. -/
theorem sinkAt1_sets {Sc ka ki : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h1 : SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) (q : BitVec 64) :
    (callRd Ss { m with dmem := st.data.dmem } q ↔ claimRd Ss m0 m q) ∧
      (callWr Ss { m with dmem := st.data.dmem } q ↔ claimWr Ss m0 m q) := by
  have h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i { m with dmem := st.data.dmem }
      ⟨{ m with dmem := st.data.dmem }, (keepSink m0).entry⟩ s := by
    rcases h1 with ⟨h0, -⟩ | hs
    · exact h0.here
    · exact hs.entry
  exact h0.sets h hS hRI hps hfa q

end

/-! ## The sets of the segments -/

/-- An access set of `SinkCodeSteps`: of the claim, the block, the runtime state and the data at the call's entry, the
boundary and the model's state. -/
abbrev SegSet : Type :=
  Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → MLoc) → BitVec 64 → Prop

/-- **`Rd`**: `claimRd` at the boundaries `0` and `1`, and `later` after them. -/
def sinkRd [Kraken.Labels] (Ss : Nat) (m0 : MachineData) (later : SegSet) : SegSet
  | _, _, _, m, 0, _, q => claimRd Ss m0 m q
  | _, _, _, m, 1, _, q => claimRd Ss m0 m q
  | c, i, σ, m, b + 2, s, q => later c i σ m (b + 2) s q

/-- **`Wr`**: `claimWr` at boundary `0`, the call's stack at boundary `1`, and `later` after them. -/
def sinkWr (Ss : Nat) (m0 : MachineData) (later : SegSet) : SegSet
  | _, _, _, m, 0, _, q => claimWr Ss m0 m q
  | _, _, _, m, 1, _, q => scratchRet m Ss q
  | c, i, σ, m, b + 2, s, q => later c i σ m (b + 2) s q

/-- **`L`**: each flag of the block that memory names, and the words `C`. The heap `merkleHeap` is empty until the flags
are allocated. -/
def sinkL (m0 : MachineData) (C : List (BitVec 64 × Nat)) (d : DataMem) : List (BitVec 64 × Nat) :=
  ((merkleHeap (frameAt m0 1344) d).flatMap fun b ↦ (List.range b.2).map fun t ↦ (b.1 + BitVec.ofNat 64 t, 1)) ++ C

/-- `sinkL` holds the word of each flag, once allocated. -/
theorem sinkL_flag {m0 : MachineData} {C : List (BitVec 64 × Nat)} (d : DataMem) (ho : OnceDone (frameAt m0 1344) d)
    (t : Nat) (ht : t < flagsLen (frameAt m0 1344) d) :
    (flagsPtr (frameAt m0 1344) d + BitVec.ofNat 64 t, 1) ∈ sinkL m0 C d :=
  List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_, mem_merkleHeap ho, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩)

/-- `sinkL` is aligned in each memory if `C` is: a flag is one byte. -/
theorem sinkL_aligned {m0 : MachineData} {C : List (BitVec 64 × Nat)} (hC : AlignedWords C) (d : DataMem) :
    AlignedWords (sinkL m0 C d) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨b, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨Or.inl rfl, Nat.mod_one _⟩
  · exact hC x hx

/-! ## The fields -/

/-- **The conclusion of the field `keep`** at the boundaries `0` and `1`: the sets do not depend on the model's state.
-/
theorem sinkSets_keep [Kraken.Labels] {Ss : Nat} {m0 : MachineData} {lr lw : SegSet} (c : Claim) (i : Nat)
    (σ : RtState) (m : MachineData) {b : Nat} (hb : b < 2) (s s' : DataMem × (Claim → MLoc)) (q : BitVec 64) :
    (sinkRd Ss m0 lr c i σ m b s q → sinkRd Ss m0 lr c i σ m b s' q) ∧
      (sinkWr Ss m0 lw c i σ m b s q → sinkWr Ss m0 lw c i σ m b s' q) := by
  match b, hb with
  | 0, _ => exact ⟨fun hq ↦ hq, fun hq ↦ hq⟩
  | 1, _ => exact ⟨fun hq ↦ hq, fun hq ↦ hq⟩

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The conclusion of the field `wrIn`** at the boundaries `0` and `1`. The `OnceLock` is in the builder's header,
which is the job's. The other writes are of the call's stack. The bytes of new flags are in no set: `calloc` is one step
of the segment, and the set holds only its stack. -/
theorem sinkWr_in {lw : SegSet} (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) {b : Nat}
    (hb : b < 2) (s : DataMem × (Claim → MLoc)) (q : BitVec 64) (hq : sinkWr Ss m0 lw c i σ m b s q) :
    JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) s.1 q ∨ scratchRet m Ss q ∨
      ((readJobP cx σ0 T sc lanes m0 msg pin a).Fresh q ∧ ¬ HeapAt (readHeap lanes m0 pin) s.1 q) := by
  match b, hb, hq with
  | 0, _, hq =>
    have hq : claimWr Ss m0 m q := hq
    rcases hq with hq | hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (Or.inl (readJ_hdr (hdr_of_sub (o := mbFlagsPtr) (n := 24) (by decide) hq)))
  | 1, _, hq => exact Or.inr (Or.inl hq)

/-- **The field `seg` at boundary `0`** for the sets `sinkRd` and `sinkWr` and the words `sinkL`: `sinkAt0_seg`. -/
theorem sinkAt0_segSets {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hb : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {lr lw : SegSet}
    {C : List (BitVec 64 × Nat)} {c : Claim} {i : Nat} {σ σ₀ : RtState} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h0 : SinkAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 0 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe (rt.at σ₀) (sinkRd Ss m0 lr c i σ m 0 s) (sinkWr Ss m0 lw c i σ m 0 s))
      (fun st₁ ↦ AtStop st₁ ∨
        (0 + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 C st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m · s')) ∨
        SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st₁ s') st :=
  sinkAt0_seg (L := sinkL m0 C) hpc hpa hpi hpf h hS hRI hps hcx hfa hb hSs h0 hsees
    (fun q hq ↦ (h0.sets h hS hRI hps hfa q).1.mp hq) fun q hq ↦ (h0.sets h hS hRI hps hfa q).2.mp hq

/-- **The field `seg` at boundary `1`** for the sets `sinkRd` and `sinkWr` and the words `sinkL`: `sinkAt1_seg`. -/
theorem sinkAt1_segSets {kc ka ki Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {lr lw : SegSet} {C : List (BitVec 64 × Nat)} {c : Claim} {i : Nat} {σ σ₀ : RtState}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h1 : SinkAt1 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 1 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe (rt.at σ₀) (sinkRd Ss m0 lr c i σ m 1 s) (sinkWr Ss m0 lw c i σ m 1 s))
      (fun st₁ ↦ AtStop st₁ ∨
        (1 + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 C st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m · s')) ∨
        SinkAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m st₁ s') st :=
  sinkAt1_seg (L := sinkL m0 C) hpc hpa hpi h hS hRI hps hcx hfa hSs sinkL_flag h1 hsees
    (fun q hq ↦ (sinkAt1_sets h1 h hS hRI hps hfa q).1.mp hq) fun _ hq ↦ hq

end

end

#guard_axioms callWr_at
#guard_axioms callRd_at
#guard_axioms SinkAt0.env
#guard_axioms SinkAt0.sets
#guard_axioms sinkAt1_sets
#guard_axioms sinkL_flag
#guard_axioms sinkL_aligned
#guard_axioms sinkSets_keep
#guard_axioms sinkWr_in
#guard_axioms sinkAt0_segSets
#guard_axioms sinkAt1_segSets

end ProverAsm.Commit.X64.Keep
