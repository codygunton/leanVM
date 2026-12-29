module

public import ProverAsm.Contract.Prove.CommitSizes
public import ProverAsm.Contract.Prove.CommitMessage
public import ProverAsm.Commit.X64.Ood.Entry.FromStart
import ProverAsm.Commit.X64.Ood.Point
import ProverAsm.Commit.X64.Absorb.ASink
import ProverAsm.Heavy

/-!
# The commitment's arguments at the end of the build

`CommitPre … startLoc` at 2656, where `layout::build` ends, asks for the message and its sizes, the rate, and the
allocation bound in the frame. **`commitArgs_of_layout`** gives them from the build's `Witness`: the message is its
stack `q`, at the address and with the length in the `Vec`'s header at `1824(%rsp)`.

The rest of `CommitPre` (the frame, the runtime, the pool, the tables and the regions) is not here. Its writer is the
carry of the loaded image (`Commit.X64.Ood.Entry.FromDrop` and what precedes it).

**Open.** `RunRows`, `ExecAt32` and `ProgAt` (lane B's executor: see `RunRows`), and that `BuildArgs` have the
fragment's
layout, which the composition of the two fragments chooses.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Ood.Entry (startLoc frameLive)

public section

/-- **The commitment's arguments** at `m`, for the message `msg`: what `CommitPre … startLoc` asks of the message, the
sizes, the rate and the live-ins. `cap` is the message's `Vec`: its length is within its capacity. -/
structure CommitArgs (msg : List K) (m : MachineData) : Prop where
  ks : KsAt m.dmem (startLoc.msg m) msg
  msgNe : startLoc.msg m ≠ 0
  cap : msg.length ≤ frameWord m 1824
  msgLen : startLoc.msgLen m = msg.length
  logN : 6 < startLoc.logN m
  rate : 1 ≤ startLoc.rate m
  sum : startLoc.logN m - 6 + startLoc.rate m ≤ 57
  lanes : ∃ nLanes, msg.length = nLanes * 2 ^ (startLoc.logN m - 6) ∧ 1 ≤ nLanes ∧ nLanes ≤ 64
  live : startLoc.liveIn m

/-- `F64` words given one by one are their bytes in order. -/
theorem ks_bytes {d : DataMem} : ∀ (xs : List K) (a : BitVec 64),
    (∀ i (h : i < xs.length), BytesAt d (a + BitVec.ofNat 64 (8 * i)) xs[i].toBytes) →
      BytesAt d a (xs.flatMap K.toBytes)
  | [], _, _ => fun i hi => by simp at hi
  | x :: xs, a, h => by
    have hl : x.toBytes.length = 8 := by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    have h0 := h 0 (by simp)
    rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero a] at h0
    refine ProverAsm.Transcript.X64Tier.BytesAt.append h0 (ks_bytes xs _ fun i hi => ?_)
    have h1 := h (i + 1) (by simpa using hi)
    rw [hl, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega]
    exact h1

/-- **The message from the `Vec` at `1824(%rsp)`**: its words, and its length within its capacity. -/
theorem vec_message {R : BitVec 64 → Prop} {q : List K} {m : MachineData}
    (h : ProverAsm.Statement.VecKAt R m.dmem (frameAt m 1824) q) :
    KsAt m.dmem (proveCommitLoc.msg m) q ∧ q.length ≤ frameWord m 1824 := by
  obtain ⟨cap, ptr, hcap, hptr, -, hle, -, -, -, hnw, hel⟩ := h
  have hp : frameWord m 1832 = ptr := by
    have := ProverAsm.Contract.Transcript.wordOf_natAt hptr
    rwa [show ProverAsm.Statement.at' (frameAt m 1824) 8 = frameAt m 1832 from frameAt_add m 1824 8] at this
  have hc : frameWord m 1824 = cap := ProverAsm.Contract.Transcript.wordOf_natAt hcap
  have hlt : ptr < 2 ^ 64 := hptr.1
  have hmsg : proveCommitLoc.msg m = BitVec.ofNat 64 ptr := by
    show BitVec.ofNat 64 (frameWord m 1832) = _
    rw [hp]
  refine ⟨⟨?_, ?_⟩, by rw [hc]; exact hle⟩
  · unfold NoWrap
    rw [hmsg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hnw
  · rw [hmsg]
    refine ks_bytes q _ fun i hi => ?_
    rw [← BitVec.ofNat_add]
    have := (ProverAsm.Commit.X64.Ood.usizeAt_of_natAt (hel i hi)).2
    rw [Nat.toUInt64_eq, UInt64.ofNat_toNat] at this
    exact this

/-- **The arguments from the `Witness`**, its sizes, the rate and the allocation bound. -/
theorem commitArgs_of_witness {R : BitVec 64 → Prop} {q : List K} {virtOut virtIn : List (List K)}
    {layout : DataMem → BitVec 64 → Prop} {logMem nLog depth steps : Nat} {m : MachineData}
    (hw : ProverAsm.Statement.WitnessAt R m.dmem (frameAt m 1824) q virtOut virtIn layout logMem nLog depth steps)
    (hs : CommitSizes q m) (h1 : 1 ≤ frameWord m 136) (h4 : frameWord m 136 ≤ 4)
    (h920 : frameWord m 920 = 2 ^ 63 - 8) : CommitArgs q m := by
  obtain ⟨hk, hc⟩ := vec_message hw.1
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := hs.clauses h1 h4
  exact ⟨hk, witness_msgNe hw, hc, a1, a2, a3, a4, a5, h920, a6⟩

/-- **The commitment's arguments from the layout and the build**: the `layout_of` fragment's `Ok` exit from `m0`, where
the run's execution and program are, then the build with that layout, from `m1`, at a rate in `1..=4` (R13). The
`Witness` at 2656 is that of some `w`, whose stack is the message. -/
theorem commitArgs_of_layout [Kraken.Labels] {rt : Runtime} {S S0 T : Nat} {σ σ0 : RtState}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {m m0 m0' m1 : MachineData} {prog : LeanIsaProgram} {κ : Nat}
    {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
    (h0 : LayoutOfFragOk rt S0 σ0 proveLayoutOfLoc m0 m0') (hr : RunRows prog img steps a)
    (he : ExecAt32 m0.dmem (execAt m0) a) (hp : ProgAt m0.dmem (reg m0 .rsi) a.prog)
    (hl : a.layout = proveLayoutOfLoc.layoutRs m0)
    (h : BuildPostRt32 rt S σ T pool wp cell tb sc proveBuildLoc a m1 m) (h1 : 1 ≤ (reg m1 .r13).toNat)
    (h4 : (reg m1 .r13).toNat ≤ 4) :
    ∃ w : ProverAsm.Model.Witness.Columns.StackWitness,
      ProverAsm.Statement.WitnessAt (fun _ => True) m.dmem (frameAt m 1824) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
        (fun d p => ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2
        (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) LeanVM.Protocol.Verifier.keccakDepth
        a.trace.keccak.size ∧
      CommitArgs w.q.toList m := by
  obtain ⟨w, hw, hs⟩ := commitSizes_of_layout h0 hr he hp hl h
  obtain ⟨_, _, -, hrsp, -, -, hsl, -⟩ := h
  have hslot : ∀ o v, (frameAt m1 o, 8, v) ∈ proveBuildLoc.slots m1 → frameWord m o = v := fun o v hv => by
    have h2 := (hsl _ hv).2
    show wordOf m.dmem (off (rspOf m) o) 8 = v
    rw [hrsp]
    exact h2
  have e136 := hslot 136 _ List.mem_cons_self
  exact ⟨w, hw, commitArgs_of_witness hw hs (by rw [e136]; exact h1) (by rw [e136]; exact h4)
    (hslot 920 _ (by simp [proveBuildLoc]))⟩

end

#guard_axioms commitArgs_of_layout

end ProverAsm.Contract.Prove
