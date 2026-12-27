module

public import ProverAsm.Commit.X64.Keep.PubExit
import ProverAsm.Heavy

/-!
# The boundary after each `lock xadd` of a sink call

`SinkAt3` is the boundary after the block's first `lock xadd`. Its snapshot (`XaddBack`) names the first call of
`complete`: the call is entered on the block's hashed builder. This module gives the boundary for each `lock xadd` of
the call, the first one too.

- `absorbFrame`: `absorb`'s frame and return address. The call's return reads no more of the stack.
- `CallIn`: a call of `complete` from the sink call, on some builder of the context's shape.
- `ClimbBack`: the snapshot. The call of `complete` is some call with `CallIn`, for the group that the machine climbs.
  Its return is at `absorb`'s epilogue in some memory that is as the snapshot on `absorb`'s frame alone (`RetIn`). A
  state at `absorb`'s epilogue has the same form of memory.
- `SinkClimb`: the boundary, with the fields of `SinkAt3` and the snapshot `ClimbBack`. `rep` is a field.
- `XaddBack.climb`, `sinkAt3_toClimb`: boundary `3` is one of these.
- `sinkClimb_stable`: the field `stable`.

Not here: the segment from one of these boundaries to the next.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)

@[expose] public section

/-- **`absorb`'s frame and return address**, for the sink call entered with the data `m`. -/
def absorbFrame (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 Absorb.fsz) (Absorb.fsz + 8) q

/-- `absorb`'s frame is in the call's stack. -/
theorem absorbFrame_stack {m : MachineData} {Ss : Nat} (hS : Absorb.fsz ≤ Ss) {q : BitVec 64} (h : absorbFrame m q) :
    scratchRet m Ss q := by
  have h1 := scratchRet_frame (m := m) hS h
  rwa [← ProverAsm.Runtime.eq_add_of_inRange h] at h1

/-- **The call `C` of `complete` is one of the sink call entered with `m`**: its stack is below `absorb`'s frame, and
its builder is at the job's addresses, with the context's leaves and cut. -/
structure CallIn [Kraken.Labels] (Sc S0 : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (m : MachineData)
    (C : Complete.Call) : Prop where
  stack_eq : C.S = Sc
  hashStack_eq : C.S0 = S0
  p_eq : reg C.m0 .rdi = frameAt m0 1344
  np_eq : C.np = pin.np
  up_eq : C.up = pin.up
  ups_eq : C.ups = pin.ups
  rsp_eq : rspOf C.m0 = rspOf m - BitVec.ofNat 64 Absorb.fsz
  leaves_eq : C.st.numLeaves = 2 ^ cx.sh.h
  cut_eq : C.st.cut = cx.sh.c
  pre : Complete.PreC C

/-- **The machine right after a `lock xadd` of the call, or at `absorb`'s epilogue**, for a memory `dc` of the past and
the claim's task at the place `pc`. `absorb` was entered at `m1` on a builder `b` of the context's shape.

- Right after a `lock xadd` of the call `C` of `complete`: its registers, its stack and its ghosts for `pc` (`XAt`), and
  its return at `absorb`'s epilogue (`RetIn`), in a memory that is as `dc` on `absorb`'s frame. The memory now is as
  `dc` on the call's stack.
- At `absorb`'s epilogue, the task is done. The memory now is as `dc` on `absorb`'s frame.

Nothing is said of the other bytes of the memory now. -/
def ClimbBack [Host] (rt : Runtime) (Ss Sc S0 : Nat) (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx)
    (ka kq w i : Nat) (m : MachineData) (pc : AbsorbPc) (st : MachineState) : Prop :=
  ∃ (d dc : DataMem) (σ₀ : RtState) (b : Builder) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool)
    (m1 : MachineData),
    (b.leaves = cx.lh ∧ b.cut = cx.sh.c ∧ b.numLeaves = 2 ^ cx.sh.h) ∧ Sink.Tail { m with dmem := d } m1 ∧
    reg m1 .rdi = frameAt m0 1344 ∧
    AbsorbPreW rt Ss 4 σ₀ b pin.np pin.up pin.ups fp done (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1 ∧
    ((∃ (C : Complete.Call) (B : Builder), CallIn Sc S0 m0 pin cx m C ∧
        XAt kq C B pc ⟨{ st.data with dmem := dc }, st.pc⟩ ∧
        RetIn (AbsorbEnd rt Ss ka σ₀ m1 b pin fp done (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)) C
          (fun q ↦ ¬ absorbFrame m q) dc ∧
        ∀ q, scratchRet m Ss q → st.data.dmem.get? q = dc.get? q) ∨
      (pc = .done ∧ AbsorbEnd rt Ss ka σ₀ m1 b pin fp done (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
        ⟨{ st.data with dmem := dc }, st.pc⟩ ∧
        ∀ q, absorbFrame m q → st.data.dmem.get? q = dc.get? q))

/-- **A boundary of the call for block `i` of claim `c` from boundary `3` on**, entered with the data `m`, before the
call's return: right after a `lock xadd`, or at `absorb`'s epilogue. The model is in the state `s`. The fields are those
of `SinkAt3`, with the snapshot `ClimbBack`. -/
structure SinkClimb [Host] (rt : Runtime) (Ss Sc S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka kq w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop where
  claim : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c
  lo : c.start ≤ i
  hi : i < c.stop
  call : ∃ σ, SinkCallAt rt Ss (keepSink m0) (readJ m0 4 pin) (readHeap 4 m0 pin) σ
      (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) { m with dmem := st.data.dmem } ∧
    RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ st.data.dmem
  once : OnceDone (frameAt m0 1344) st.data.dmem
  rep : readPRep cx σ0 T sc 4 m0 pin w st.data.dmem s
  kept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh m.dmem st.data.dmem
  ret : word st.data.dmem (rspOf m) = word m.dmem (rspOf m)
  next : mBl (winTask cx pin w) c (i + 1) (s.2 c)
  loc : ∃ pc, s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some pc ∧
    ClimbBack rt Ss Sc S0 m0 msg pin cx ka kq w i m pc st

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The snapshot of boundary `3` is one of these**, the call's stack off the nodes and the counters. -/
theorem XaddBack.climb {ka kq i : Nat} {m : MachineData} {pc : AbsorbPc} {st : MachineState}
    (h : XaddBack rt Ss Sc S0 m0 msg pin cx ka kq w i m pc st) (hSs : Absorb.fsz ≤ Ss)
    (hoff : ∀ q, scratchRet m Ss q →
      ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q) :
    ClimbBack rt Ss Sc S0 m0 msg pin cx ka kq w i m pc st := by
  obtain ⟨d, dc, σ₀, b, fp, done, m1, hb, hT, h5, hA, hcase, hag⟩ := h
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail hT).trans rfl
  refine ⟨d, dc, σ₀, b, fp, done, m1, hb, hT, h5, hA, ?_⟩
  rcases hcase with ⟨C, B, sx, hxC, hX, dF, hq, hr⟩ | ⟨hd, hE⟩
  · refine Or.inl ⟨C, B, ?_, hX, ⟨dF, fun q hq' ↦ hq q (hoff q (absorbFrame_stack hSs ?_)), hr⟩, hag⟩
    · exact
        { stack_eq := hxC.stack_eq
          hashStack_eq := hxC.hashStack_eq
          p_eq := hxC.p_eq.trans h5
          np_eq := hxC.np_eq
          up_eq := hxC.up_eq
          ups_eq := hxC.ups_eq
          rsp_eq := hxC.rsp_eq.trans (by rw [hrsp])
          leaves_eq := by rw [hxC.st_eq, Absorb.hashedSt_numLeaves]; exact hb.2.2
          cut_eq := by rw [hxC.st_eq, Absorb.hashedSt_cut]; exact hb.2.1
          pre := hxC.pre }
    · exact Classical.byContradiction fun h' ↦ hq' h'
  · exact Or.inr ⟨hd, hE, fun q hq ↦ hag q (absorbFrame_stack hSs hq)⟩

/-- The snapshot of the machine holds in each memory with the same call's stack. -/
theorem ClimbBack.memory {ka kq i : Nat} {m : MachineData} {pc : AbsorbPc} {st : MachineState} {M' : DataMem}
    (h : ClimbBack rt Ss Sc S0 m0 msg pin cx ka kq w i m pc st) (hSs : Absorb.fsz ≤ Ss)
    (hk : ∀ q, scratchRet m Ss q → M'.get? q = st.data.dmem.get? q) :
    ClimbBack rt Ss Sc S0 m0 msg pin cx ka kq w i m pc ⟨{ st.data with dmem := M' }, st.pc⟩ := by
  obtain ⟨d, dc, σ₀, b, fp, done, m1, h1, h2, h3, h4, hcase⟩ := h
  refine ⟨d, dc, σ₀, b, fp, done, m1, h1, h2, h3, h4, ?_⟩
  rcases hcase with ⟨C, B, q1, q2, q3, q4⟩ | ⟨q1, q2, q3⟩
  · exact Or.inl ⟨C, B, q1, q2, q3, fun q hq ↦ (hk q hq).trans (q4 q hq)⟩
  · exact Or.inr ⟨q1, q2, fun q hq ↦ (hk q (absorbFrame_stack hSs hq)).trans (q3 q hq)⟩

/-- **Boundary `3` is one of these boundaries.** -/
theorem sinkAt3_toClimb {ka kq : Nat} (hSs : Absorb.fsz ≤ Ss) {c : Claim} {i : Nat} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s) :
    SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s := by
  obtain ⟨σ, hc, -⟩ := id h3.call
  obtain ⟨-, -, -, -, -, -, -, hsJ, -⟩ := id hc
  obtain ⟨pc, hpc, hb⟩ := h3.loc
  exact
    { claim := h3.claim
      lo := h3.lo
      hi := h3.hi
      call := h3.call
      once := h3.once
      rep := h3.rep
      kept := h3.kept
      ret := h3.ret
      next := h3.next
      loc := ⟨pc, hpc, hb.climb hSs fun q hq hq' ↦ hsJ q hq (merkleJ_builder hq')⟩ }

/-- **The field `stable` of `SinkCodeSteps`** at each of these boundaries (`sinkAt3_stable`). Another claim makes one
step of the model. The registers and the call's stack are the same, and the snapshot reads no other byte of the memory
now. -/
theorem sinkClimb_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hSs : Absorb.fsz ≤ Ss)
    {ka kq : Nat} (c : Claim) (i : Nat) (m : MachineData) (st : MachineState) (s s' : DataMem × (Claim → MLoc))
    (M' : DataMem) (h3 : SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hstep : OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s')
    (hM : readPRep cx σ0 T sc 4 m0 pin w M' s')
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M')
    (hk : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) :
    SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  have hloc : s'.2 c = s.2 c := by
    rcases hstep with rfl | ⟨c', -, hcc, f, -, rfl⟩
    · rfl
    · have hne : c ≠ c' := fun e ↦ hcc.1 (congrArg Claim.worker e)
      simp only [liftStep, hne, ↓reduceIte]
  obtain ⟨σ, hc, -⟩ := h3.call
  obtain ⟨pc, hpc, hb⟩ := h3.loc
  exact
    { claim := h3.claim
      lo := h3.lo
      hi := h3.hi
      call := sinkCall_stable hc hk hrt
      once := sinkOnce_stable h hS hps h3.rep h3.once hstep hM
      rep := hM
      kept := fun q hq hm ↦ hkept q hq (h3.kept q hq hm)
      ret := (word_same fun _ hi ↦
        hk _ (Or.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi)))).trans h3.ret
      next := by rw [hloc]; exact h3.next
      loc := ⟨pc, by rw [hloc]; exact hpc, hb.memory hSs fun q hq ↦ hk q (Or.inl hq)⟩ }

end

end

#guard_axioms XaddBack.climb
#guard_axioms ClimbBack.memory
#guard_axioms sinkAt3_toClimb
#guard_axioms sinkClimb_stable

end ProverAsm.Commit.X64.Keep
