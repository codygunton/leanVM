module

public import ProverX64V3Clmul.Ntt.HandOver.OwnWalk
public import ProverX64V3Clmul.Ntt.Transform.ValHoJob
public import Elf.X64.Sym.WalkIn
public import ProverX64V3Clmul.Runtime.StepsKit.Env

/-!
# The hand-over closure's own code in the pool's segments

The parts of the trampoline's own code (`StepsKit.Own`) for the hand-over's closure
(`TwiddlesAdditiveNttF64Closure0.code`, placed at `kH`) that its walks give (`HandOver.OwnWalk`), for a claim `cl`
entered from `m0` in the dispatch entered from `m`:

- `Call.hoCC`: the claim's closure context (`HandOver.CCtx`) at the hand-over's arguments;
- the own code's access sets `Call.hoRd` (the closure's frame, 40 bytes from `rspOf m0 - 32`, and the job's
  regions) and `hoWr` (the frame), and its private bytes `hoPriv` (the claim's stack), each off the
  pool's counter `Ctr m`;
- `Call.ho_lift`: a step within the walks' sets is a `SegStepIn` step within `hoRd` and `hoWr`, the frame and the
  job's regions off the counter;
- `Call.others_of_frame`: a change of the frame only changes no byte off the claim's own stack;
- `Call.ho_ownEntry`: from the claim's entry, the own code reaches a stop entry or the sink's entry for the
  claim's first block (`HandOver.CallW`), only the frame changed;
- `Call.ho_ownRet`: from block `i`'s call's return, a stop entry, the sink's entry for block `i + 1`, or the
  closure's return after the claim's last block, only the frame changed;
- `Call.hoMid` (`Own.Mid`, over the model's facts `Mo` on the claim's blocks), `Call.hoCall` (`Own.Call`), `hoKf`
  (`Own.Kf`): the own code's boundaries; `Call.ho_start`, `Call.ho_own`, `Call.ho_ret`, `Call.hoMid_stable`,
  `Call.ho_excl`: the cores of `TrampOwnPart`'s `start`, `own` (its walk part), `ret`, `stableOwn` and `exclOwn` at
  two own-code points; `Call.hoCC_wOk`: the walks' hypotheses from the pool's precondition on a claim.

`ValHoOwnPart` builds the concrete `Own` from these, with the envelope (`StepsKit.Env`), `Mo`, the sink-entry
facts and the assembly of `TrampOwnPart`.

The frame inside `drain`'s scratch stack and off the counter is a hypothesis (`FrameIn`), from the claim's stack placed
there (`TrampOwnPart.start`'s premise, gap F3 of `CodeSteps.start`) and the counter off that stack.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.HandOver (CCtx Ctx LoopAt CallW site)
open ProverX64V3Clmul.Runtime.StepsKit (Ctr)

@[expose] public section

namespace Call
variable [Kraken.Labels] (c : Call)

/-- **A claim's closure context**: the hand-over's arguments, `Sd` bytes of stack, the runtime at `σc` with the
workers' scratches holding `lines`, the claim `cl` entered from `m0`. -/
def hoCC (Sd : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (cl : Claim) (m0 : MachineData) : CCtx :=
  { toHoArgs := c.hoArgs, S := Sd, cell := c.cell, c := cl, σ0 := σc, lines := lines, m0 := m0 }

/-- **The own code's reads**, a claim entered from `m0`: the closure's frame and the job's regions, off the
counter. -/
def hoRd (m m0 : MachineData) (q : BitVec 64) : Prop :=
  (InRange (rspOf m0 - 32#64) 40 q ∨ InRegions c.hoArgs.rs q) ∧ ¬ Ctr m q

end Call

/-- **The own code's writes**, a claim entered from `m0`: the closure's frame, off the counter. -/
def hoWr (m m0 : MachineData) (q : BitVec 64) : Prop := InRange (rspOf m0 - 32#64) 40 q ∧ ¬ Ctr m q

/-- **A claim's private bytes**: its stack and return address, inside `drain`'s scratch stack and off the counter.
`CodeSteps.seg` keeps the private bytes of every concurrent claim's entry with a stack apart, wherever that stack is:
a byte outside `drain`'s scratch stack could be the job's. -/
def hoPriv (Sd : Nat) (m m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 Sd q ∧ scratch m (Sd + drainFrame) q ∧ ¬ Ctr m q

/-- **The frame of a claim entered from `m0`** is inside `drain`'s scratch stack and off the counter. -/
def FrameIn (Sd : Nat) (m m0 : MachineData) : Prop :=
  ∀ q, InRange (rspOf m0 - 32#64) 40 q → scratch m (Sd + drainFrame) q ∧ ¬ Ctr m q

section
variable [Host] {c : Call} {Sd : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {cl : Claim}
  {m m0 : MachineData} {rt : Runtime}

omit [Host] in
/-- The own code's accesses are off the counter. -/
theorem Call.hoRd_ctr {q : BitVec 64} (h : c.hoRd m m0 q ∨ hoWr m m0 q) : ¬ Ctr m q :=
  h.elim (·.2) (·.2)

omit [Host] in
/-- A claim's private bytes are off the counter. -/
theorem hoPriv_ctr {q : BitVec 64} (h : hoPriv Sd m m0 q) : ¬ Ctr m q := h.2.2

/-- **A walk's step within the frame and the job's regions is a `SegStepIn` step** within `hoRd` and `hoWr`,
the frame and the job's regions off the counter. -/
theorem Call.ho_lift (hF : ∀ q, InRange (rspOf m0 - 32#64) 40 q → ¬ Ctr m q)
    (hR : ∀ q, InRegions c.hoArgs.rs q → ¬ Ctr m q) (mf : DataMem) :
    ∀ s P, step1Acc ((c.hoCC Sd σc lines cl m0).loopCtx mf).ORd ((c.hoCC Sd σc lines cl m0).loopCtx mf).OWr
      Host.exe s P → SegStepIn Host.exe rt (c.hoRd m m0) (hoWr m m0) s P :=
  fun _ _ h ↦ .inl (.inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono
    (fun q hq ↦ ⟨hq, hq.elim (hF q) (hR q)⟩) (fun q hq ↦ ⟨hq, hF q hq⟩) h)))

/-- **A change of the frame only changes no byte off the claim's own stack.** -/
theorem Call.others_of_frame (h : (c.hoCC Sd σc lines cl m0).WOk) {d d' : DataMem}
    (hs : SameOutside d d' (InRange (rspOf m0 - 32#64) 40)) {q : BitVec 64} (hq : ¬ scratchRet m0 Sd q) :
    d'.get? q = d.get? q :=
  hs q fun hin ↦ by
    obtain ⟨e, hi⟩ := HandOver.inRange_base hin
    exact hq (by rw [← e]; exact h.frame_stack hi)

omit [Host] in
/-- `InRange a n` within `InRange a n'` for `n ≤ n'`. -/
theorem inRange_mono_len {a q : BitVec 64} {n n' : Nat} (hn : n ≤ n') (h : InRange a n q) : InRange a n' q := by
  unfold InRange at h ⊢
  omega

variable {kH : Nat}

/-- **The own code from the claim's entry**: a stop entry, or the sink's entry for the claim's first block, the
frame's bytes from `8` those of `mf` after the pushes (the closure's return address `m0`'s), only the frame
changed. -/
theorem Call.ho_ownEntry (hp : Placed TwiddlesAdditiveNttF64Closure0.code kH)
    (h : (c.hoCC Sd σc lines cl m0).WOk)
    (hF : ∀ q, InRange (rspOf m0 - 32#64) 40 q → ¬ Ctr m q) (hR : ∀ q, InRegions c.hoArgs.rs q → ¬ Ctr m q) :
    Eventually (SegStepIn Host.exe rt (c.hoRd m m0) (hoWr m m0)) (fun st ↦ AtStop st ∨
      (SameOutside m0.dmem st.data.dmem (InRange (rspOf m0 - 32#64) 40) ∧ Kept m0.dmem st.data.dmem ∧
        st.pc = c.a.sink.entry ∧ ∃ mf d, (c.hoCC Sd σc lines cl m0).Pushed mf ∧
          (∀ j < 8, mf.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
          LoopAt ((c.hoCC Sd σc lines cl m0).loopCtx mf) cl.start cl.start d ∧
          CallW ((c.hoCC Sd σc lines cl m0).loopCtx mf) kH cl.start d st.data)) ⟨m0, Host.addrOf (kH + 0)⟩ := by
  refine (HandOver.entryW h hp (c.ho_lift hF hR _)).bindR fun st1 ⟨hpc1, hpush, hsame, hk1, hd1⟩ ↦ ?_
  refine (HandOver.taskW (h.loop st1.data.dmem) HandOver.hoCode hp (c.ho_lift hF hR _) hd1 hpc1).monoR
    fun st2 h2 ↦ ?_
  rcases h2 with hs | ⟨hpc2, hc⟩
  · exact .inl hs
  · refine .inr ⟨fun q hq ↦ ?_, fun q hq ↦ hc.kept q (hk1 q hq), hpc2, st1.data.dmem, st1.data, hpush,
      fun j hj ↦ hsame _ fun hin ↦ ?_, hd1, hc⟩
    · rw [hc.same q fun hin ↦ hq (inRange_mono_len (by decide) hin)]
      exact hsame q fun hin ↦ hq (inRange_mono_len (by decide) hin)
    · have hF32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := h.F_toNat
      have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := h.rsp_lt
      have hs32 : 32 ≤ (rspOf m0).toNat := Nat.le_trans h.s32 h.S_le
      change InRange (rspOf m0 - 32#64) 32 _ at hin
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega

/-- **The own code from block `i`'s call's return** (`i + 1` the next block): a stop entry, the sink's entry for
block `i + 1`, or, after the claim's last block, the closure's return; only the frame changed. -/
theorem Call.ho_ownRet (hp : Placed TwiddlesAdditiveNttF64Closure0.code kH)
    (h : (c.hoCC Sd σc lines cl m0).WOk)
    (hF : ∀ q, InRange (rspOf m0 - 32#64) 40 q → ¬ Ctr m q) (hR : ∀ q, InRegions c.hoArgs.rs q → ¬ Ctr m q)
    {mf : DataMem} (hpush : (c.hoCC Sd σc lines cl m0).Pushed mf)
    (hret : ∀ j < 8, mf.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    {i : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (kH + site.ret))
    (hd : LoopAt ((c.hoCC Sd σc lines cl m0).loopCtx mf) i (i + 1) st.data) (hk : Kept m0.dmem st.data.dmem) :
    Eventually (SegStepIn Host.exe rt (c.hoRd m m0) (hoWr m m0)) (fun st₁ ↦ AtStop st₁ ∨
      (SameOutside st.data.dmem st₁.data.dmem (InRange (rspOf m0 - 32#64) 40) ∧
        Kept st.data.dmem st₁.data.dmem ∧
        ((st₁.pc = c.a.sink.entry ∧ ∃ d, LoopAt ((c.hoCC Sd σc lines cl m0).loopCtx mf) (i + 1) (i + 1) d ∧
            d.dmem = st.data.dmem ∧ CallW ((c.hoCC Sd σc lines cl m0).loopCtx mf) kH (i + 1) d st₁.data) ∨
          (cl.stop = i + 1 ∧ st₁.pc = retOf m0 ∧ rspOf st₁.data = rspOf m0 + 8#64 ∧ Saved m0 st₁.data ∧
            st₁.data.df = false)))) st := by
  refine (HandOver.retW (h.loop mf) HandOver.hoCode hp (c.ho_lift hF hR _) hd hpc).bindR
    fun st2 ⟨hd2, h2⟩ ↦ ?_
  rcases h2 with ⟨hpc2, hl2⟩ | ⟨hpc2, hlast, hl2⟩
  · refine (HandOver.taskW (h.loop mf) HandOver.hoCode hp (c.ho_lift hF hR _) hl2 hpc2).monoR fun st3 h3 ↦ ?_
    rcases h3 with hs | ⟨hpc3, hc⟩
    · exact .inl hs
    · refine .inr ⟨fun q hq ↦ ?_, fun q hq ↦ hc.kept q (by rw [hd2]; exact hq), .inl ⟨hpc3, st2.data, hl2, hd2, hc⟩⟩
      rw [hc.same q fun hin ↦ hq (inRange_mono_len (by decide) hin), hd2]
  · refine (HandOver.exitW h hp (c.ho_lift hF hR _) hpush hret hpc2 hl2 (by rw [hd2]; exact hk)).monoR
      fun st3 ⟨hpc3, hrsp3, hsv3, hdf3, hd3⟩ ↦ .inr ⟨fun q _ ↦ by rw [hd3, hd2], fun q hq ↦ by rw [hd3, hd2]; exact hq,
        .inr ⟨hlast, hpc3, hrsp3, hsv3, hdf3⟩⟩

end


/-! ## The start of a block's own code and its stability -/

section
variable [Host] (c : Call) (Sd : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (kH : Nat)
  {Loc : Type} (Mo : Claim → MachineData → Nat → DataMem × (Claim → Loc) → Prop)

/-- **The start of block `i`'s own code** (`Own.Mid`), a claim `cl` entered from `m0`, the model's facts `Mo` on
the claim's blocks from `i`: the walks' hypotheses, the frame placed (`FrameIn`), mapped memory kept; at the claim's
first block, the closure's entry from `m0`'s registers with the frame's bytes `m0`'s; after it, the return of block
`t`'s call (`i = t + 1`), the frame's bytes from `8` those of `mf` after the pushes. -/
def Call.hoMid (cl : Claim) (m0 : MachineData) (i : Nat) (st : MachineState) (s : DataMem × (Claim → Loc)) :
    Prop :=
  Mo cl m0 i s ∧ (c.hoCC Sd σc lines cl m0).WOk ∧ FrameIn Sd m m0 ∧
    Kept m0.dmem st.data.dmem ∧
    ((i = cl.start ∧ st.pc = Host.addrOf (kH + 0) ∧ st.data = { m0 with dmem := st.data.dmem } ∧
        ∀ q, InRange (rspOf m0 - 32#64) 40 q → st.data.dmem.get? q = m0.dmem.get? q) ∨
      (st.pc = Host.addrOf (kH + site.ret) ∧ ∃ t, i = t + 1 ∧ ∃ mf, (c.hoCC Sd σc lines cl m0).Pushed mf ∧
        (∀ j < 8, mf.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
        LoopAt ((c.hoCC Sd σc lines cl m0).loopCtx mf) t (t + 1) st.data))

variable {c Sd σc lines m kH Mo}

/-- A frame byte is a private byte, the frame placed (`FrameIn`). -/
theorem Call.frame_priv {cl : Claim} {m0 : MachineData} (h : (c.hoCC Sd σc lines cl m0).WOk)
    (hF : FrameIn Sd m m0) {q : BitVec 64}
    (hq : InRange (rspOf m0 - 32#64) 40 q) : hoPriv Sd m m0 q := by
  obtain ⟨e, hi⟩ := HandOver.inRange_base hq
  exact ⟨by rw [← e]; exact h.frame_stack hi, hF q hq⟩

/-- **`stableOwn`'s core**: the start of a block's own code survives a change of memory that keeps mapped memory
mapped, the claim's private bytes and the job's regions, and a model step that keeps `Mo`. -/
theorem Call.hoMid_stable {cl : Claim} {m0 : MachineData} {i : Nat} {st : MachineState}
    {s s' : DataMem × (Claim → Loc)} {M' : DataMem} (hmid : c.hoMid Sd σc lines m kH Mo cl m0 i st s)
    (hmo : Mo cl m0 i s') (hk : Kept st.data.dmem M') (hpv : ∀ q, hoPriv Sd m m0 q → M'.get? q = st.data.dmem.get? q)
    (hrs : ∀ q, InRegions c.hoArgs.rs q → M'.get? q = st.data.dmem.get? q) :
    c.hoMid Sd σc lines m kH Mo cl m0 i ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  obtain ⟨-, hw, hF, hk0, hcase⟩ := hmid
  refine ⟨hmo, hw, hF, fun q hq ↦ hk q (hk0 q hq), ?_⟩
  obtain ⟨d, pc⟩ := st
  rcases hcase with ⟨hi, hpc, hst, hfr⟩ | ⟨hpc, t, hit, mf, hpush, hret, hl⟩
  · refine .inl ⟨hi, hpc, ?_, fun q hq ↦ (hpv q (c.frame_priv hw hF hq)).trans (hfr q hq)⟩
    change ({ d with dmem := M' } : MachineData) = { m0 with dmem := M' }
    simp only at hst
    rw [hst]
  · refine .inr ⟨hpc, t, hit, mf, hpush, hret, ⟨hl.lo, hl.hi, hl.rc, hl.rb, hl.re, hl.rsp, hl.saved,
      fun j h8 hj ↦ ?_, hl.env.of_agree hrs, fun j hj ↦ hk _ (hl.frMapped j hj), hl.df⟩⟩
    exact (hpv _ (c.frame_priv hw hF (HandOver.inRange_add' hj))).trans (hl.frame j h8 hj)

/-- **The own code writes only its claim's own stack.** -/
theorem Call.hoWr_stack {cl : Claim} {m0 : MachineData} (h : (c.hoCC Sd σc lines cl m0).WOk) {q : BitVec 64}
    (hq : hoWr m m0 q) : scratchRet m0 Sd q := by
  obtain ⟨e, hi⟩ := HandOver.inRange_base hq.1
  rw [← e]
  exact h.frame_stack hi

/-- **`exclOwn` at two points of the own code**: a byte that the own code of a claim writes is none of another
claim's own code's reads or writes, unless it is on both claims' stacks (`hsa`). At a byte off the claim's own stack
this holds of any two claims, two placed at one stack in `drain`'s scratch stack too, for which `StacksApart` is
false. -/
theorem Call.ho_excl {cl cl' : Claim} {m0 m0' : MachineData} (h : (c.hoCC Sd σc lines cl m0).WOk)
    (h' : (c.hoCC Sd σc lines cl' m0').WOk) {q : BitVec 64} (hsa : scratchRet m0 Sd q → ¬ scratchRet m0' Sd q)
    (hq : hoWr m m0 q) : ¬ c.hoRd m m0' q ∧ ¬ hoWr m m0' q := by
  have hs := c.hoWr_stack h hq
  have hf' : ¬ InRange (rspOf m0' - 32#64) 40 q := fun hin ↦ by
    obtain ⟨e', hi'⟩ := HandOver.inRange_base hin
    exact hsa hs (by rw [← e']; exact h'.frame_stack hi')
  exact ⟨fun hr ↦ hr.1.elim hf' (h.stackRs q hs), fun hw ↦ hf' hw.1⟩

end


/-! ## Across a block's call -/

section
variable [Host] (c : Call) (Sd : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (kH : Nat)

/-- **What the own code keeps across block `i`'s call** (`Own.Call`), a claim `cl` entered from `m0`, the call
entered at `m1`: the walks' hypotheses, the frame placed (`FrameIn`), mapped memory kept, and the head of task `i`
(`d`, the frame's bytes from `8` those of `mf` after the pushes) from which the own code reached the sink's entry
(`CallW`). -/
def Call.hoCall (cl : Claim) (m0 : MachineData) (i : Nat) (_σ : RtState) (m1 : MachineData) : Prop :=
  (c.hoCC Sd σc lines cl m0).WOk ∧ FrameIn Sd m m0 ∧
    Kept m0.dmem m1.dmem ∧ ∃ mf d, (c.hoCC Sd σc lines cl m0).Pushed mf ∧
      (∀ j < 8, mf.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) ∧
      LoopAt ((c.hoCC Sd σc lines cl m0).loopCtx mf) i i d ∧
      CallW ((c.hoCC Sd σc lines cl m0).loopCtx mf) kH i d m1

/-- **What the own code needs of memory during the call** (`Own.Kf`): the frame's bytes from `8` (the pushes, the
closure's return address) those at the call's entry `m1`. -/
def hoKf (m0 m1 : MachineData) (M : DataMem) : Prop :=
  ∀ j, 8 ≤ j → j < 40 →
    M.get? (rspOf m0 - 32#64 + BitVec.ofNat 64 j) = m1.dmem.get? (rspOf m0 - 32#64 + BitVec.ofNat 64 j)

variable {c Sd σc lines m kH} {Loc : Type} {Mo : Claim → MachineData → Nat → DataMem × (Claim → Loc) → Prop}

/-- **`ret`'s core**: at block `i`'s call's return (the sink's `done`: back at the call's return address, RSP 8
above, the callee-saved registers and mapped memory kept, the direction flag clear), the frame's bytes from `8`
kept (`hoKf`) and the job's words in memory, the own code is at the start of block `i + 1`. -/
theorem Call.ho_ret {cl : Claim} {m0 : MachineData} {i : Nat} {σ : RtState} {m1 : MachineData} {st : MachineState}
    {s : DataMem × (Claim → Loc)} (hc : c.hoCall Sd σc lines m kH cl m0 i σ m1) (hmo : Mo cl m0 (i + 1) s)
    (hpc : st.pc = retOf m1) (hrsp : rspOf st.data = rspOf m1 + 8#64) (hsv : Saved m1 st.data)
    (hdf : st.data.df = false) (hkf : hoKf m0 m1 st.data.dmem) (henv : c.hoArgs.Env st.data.dmem) :
    c.hoMid Sd σc lines m kH Mo cl m0 (i + 1) st s := by
  obtain ⟨hw, hF, hk0, mf, d, hpush, hret, hl, hcw⟩ := hc
  refine ⟨hmo, hw, hF, fun q hq ↦ hsv.2 q (hk0 q hq), .inr ⟨hpc.trans hcw.ret, i, rfl, mf, hpush, hret,
    ⟨hl.lo, hl.hi, (hsv.1 _ rfl).trans hcw.rc, (hsv.1 _ rfl).trans ((hcw.regs _ (by simp)).trans hl.rb),
      (hsv.1 _ rfl).trans hcw.re, hrsp.trans (congrArg (· + 8#64) hcw.rsp), fun r hr ↦ ?_, fun j h8 hj ↦ ?_,
      henv, fun j hj ↦ hsv.2 _ (hcw.kept _ (hl.frMapped j hj)), hdf⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact (hsv.1 _ rfl).trans ((hcw.regs _ (by simp)).trans (hl.saved _ (by simp)))
  · refine (hkf j h8 hj).trans ((hcw.same _ fun hin ↦ ?_).trans (hl.frame j h8 hj))
    have hj40 : j < 40 := hj
    change (rspOf m0 - 32#64 + BitVec.ofNat 64 j - (rspOf m0 - 32#64)).toNat < 8 at hin
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hin
    omega

end


/-! ## A claim's entry -/

section
variable [Host] {c : Call} {Sd : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} {kH : Nat}
  {cl : Claim} {m0 : MachineData}

/-- **The walks' hypotheses at a claim's entry**, from the pool's precondition on the claim (`ClaimPre`, the job's
environment its RDI, the claim's stack off the job's bytes), the claim one of the job's tasks, the job's numbers,
`32` bytes of stack and the job's words in memory. -/
theorem Call.hoCC_wOk (hlr : c.hoArgs.lr ≤ 63) (hdh : 2 ^ c.hoArgs.lr ∣ c.hoArgs.held)
    (hfh : c.hoArgs.firstRow + c.hoArgs.held < 2 ^ 64) (hs32 : 32 ≤ Sd) (hnw : ∀ r ∈ c.hoArgs.rs, NoWrap r.1 r.2)
    {T n : Nat} (hn : n = c.hoArgs.held / 2 ^ c.hoArgs.lr) (hcl : ClaimOf T n cl) {job : Job} {cell : BitVec 64}
    (hcp : ClaimPre Sd job cell (fun _ ↦ True) c.hoArgs.Jc (fun _ _ ↦ True) cl m0) (hdata : job.data = c.hoArgs.env)
    (henv : c.hoArgs.Env m0.dmem) : (c.hoCC Sd σc lines cl m0).WOk :=
  ⟨hlr, hdh, hfh, hs32, hnw, hcl.1, by have := hcl.2.1; rw [hn] at this; exact this, hcp.1.trans hdata, hcp.2.1,
    hcp.2.2.1, hcp.2.2.2.1, fun p hp hr ↦ hcp.2.2.2.2.2.1 p hp (.inl hr), henv, hcp.2.2.2.2.2.2.2.2.2⟩

/-- **`start`'s core**: a claim entered at the closure's entry is at the start of its first block's own code. -/
theorem Call.ho_start {Loc : Type} {Mo : Claim → MachineData → Nat → DataMem × (Claim → Loc) → Prop}
    {s : DataMem × (Claim → Loc)} (hw : (c.hoCC Sd σc lines cl m0).WOk)
    (hF : FrameIn Sd m m0) (hmo : Mo cl m0 cl.start s) {entry : Int64}
    (hentry : entry = Host.addrOf (kH + 0)) : c.hoMid Sd σc lines m kH Mo cl m0 cl.start ⟨m0, entry⟩ s :=
  ⟨hmo, hw, hF, fun _ h ↦ h, .inl ⟨rfl, hentry, rfl, fun _ _ ↦ rfl⟩⟩

end


/-! ## The own code from the start of a block -/

section
variable [Host] {c : Call} {Sd : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} {kH : Nat}
  {cl : Claim} {m0 : MachineData} {rt : Runtime} {Loc : Type}
  {Mo : Claim → MachineData → Nat → DataMem × (Claim → Loc) → Prop}

/-- **`own`'s core**: from the start of block `i`'s own code, with the job's words in memory and the job's regions
off the counter, the own code within `hoRd` and `hoWr` reaches a stop entry, or, changing only the frame and
keeping mapped memory mapped, the sink's entry for block `i` (`hoCall`) or, after the claim's last block, the
claim's return. -/
theorem Call.ho_own (hp : Placed TwiddlesAdditiveNttF64Closure0.code kH) {i : Nat} {st : MachineState}
    {s : DataMem × (Claim → Loc)} (hmid : c.hoMid Sd σc lines m kH Mo cl m0 i st s)
    (henv : c.hoArgs.Env st.data.dmem) (hR : ∀ q, InRegions c.hoArgs.rs q → ¬ Ctr m q) :
    Eventually (SegStepIn Host.exe rt (c.hoRd m m0) (hoWr m m0)) (fun st₁ ↦ AtStop st₁ ∨
      (SameOutside st.data.dmem st₁.data.dmem (InRange (rspOf m0 - 32#64) 40) ∧
        Kept st.data.dmem st₁.data.dmem ∧
        ((i < cl.stop ∧ st₁.pc = c.a.sink.entry ∧ ∀ σ, c.hoCall Sd σc lines m kH cl m0 i σ st₁.data) ∨
          (i = cl.stop ∧ st₁.pc = retOf m0 ∧ rspOf st₁.data = rspOf m0 + 8#64 ∧ Saved m0 st₁.data ∧
            st₁.data.df = false)))) st := by
  obtain ⟨-, hw, hF, hk0, hcase⟩ := hmid
  rcases hcase with ⟨rfl, hpc, hst, hfr0⟩ | ⟨hpc, t, rfl, mf, hpush, hret, hl⟩
  · obtain ⟨d, pc⟩ := st
    simp only at hpc hst hfr0 hk0 henv ⊢
    subst hpc
    have hr : rspOf d = rspOf m0 := by rw [hst]; rfl
    have hF32 : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
    have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
    have hs32 : 32 ≤ (rspOf m0).toNat := Nat.le_trans hw.s32 hw.S_le
    have hw' : (c.hoCC Sd σc lines cl d).WOk := by
      have hso := hw.stackOk
      refine ⟨hw.lr, hw.dvdHeld, hw.fh, hw.s32, hw.nw, hw.lt, hw.stop_le, ?_, ?_, ?_, ?_, ?_, henv, ?_⟩
      · rw [hst]; exact hw.rdi
      · rw [hst]; exact hw.rsi
      · rw [hst]; exact hw.rdx
      · rw [hst]; exact ⟨hso.1, hso.2.1, fun j hj ↦ hk0 _ (hso.2.2 j hj)⟩
      · rw [hst]; exact hw.stackRs
      · rw [hst]; exact hw.df
    have e1 : c.hoRd m d = c.hoRd m m0 := by unfold Call.hoRd; rw [hr]
    have e2 : hoWr m d = hoWr m m0 := by unfold hoWr; rw [hr]
    rw [← e1, ← e2]
    refine (c.ho_ownEntry (rt := rt) hp hw' (by rw [hr]; exact fun q hq ↦ (hF q hq).2) hR).monoR fun st₁ h ↦ h.elim .inl
      fun ⟨hs, hk, hpc1, mf, dh, hpush, hret, hl, hcw⟩ ↦ .inr ⟨by rw [← hr]; exact hs, hk, .inl ⟨hw.lt, hpc1,
        fun _ ↦ ⟨hw, hF, fun q hq ↦ hk q (hk0 q hq), mf, dh, ?_, fun j hj ↦ ?_, ?_, ?_⟩⟩⟩
    · rw [hst] at hpush; exact hpush
    · have hin : InRange (rspOf m0 - 32#64) 40 (rspOf m0 + BitVec.ofNat 64 j) := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      rw [← hfr0 _ hin, ← hr]
      exact hret j hj
    · rw [hst] at hl
      exact ⟨hl.lo, hl.hi, hl.rc, hl.rb, hl.re, hl.rsp, hl.saved, hl.frame, hl.env, hl.frMapped, hl.df⟩
    · rw [hst] at hcw
      exact ⟨hcw.c0, hcw.rdi, hcw.rsi, hcw.rdx, hcw.rcx, hcw.rsp, hcw.regs, hcw.rc, hcw.re, hcw.same, hcw.kept,
        hcw.df, hcw.ret⟩
  · refine (c.ho_ownRet (rt := rt) hp hw (fun q hq ↦ (hF q hq).2) hR hpush hret hpc hl hk0).monoR fun st₁ h ↦
      h.elim .inl fun ⟨hs, hk, h3⟩ ↦ .inr ⟨hs, hk, h3.elim
        (fun ⟨hpc3, dh, hl3, _, hcw⟩ ↦ .inl ⟨hl3.hi, hpc3, fun _ ↦ ⟨hw, hF, fun q hq ↦ hk q (hk0 q hq), mf, dh,
          hpush, hret, hl3, hcw⟩⟩)
        (fun ⟨hlast, hrest⟩ ↦ .inr ⟨hlast.symm, hrest⟩)⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
