module

public import ProverAsm.Commit.X64.Keep.RunStable
public import ProverAsm.Commit.X64.Keep.PubAnchor
public import ProverAsm.Commit.X64.Absorb.OnceDone
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A sink call from its first load of the `Once` word to the second

`absorb` tests the value that it loaded. `0` goes on to the claim. Each other value calls `OnceLock::initialize`, which
loads the word again. Other claims can move between the two loads.

- `ClaimFrame.facts`: the builder in R15 and the blocks' count `cx.G0` in the frame's slot at 24. `ClaimFrame.ret`: the
  call's return address is the entry's.
- `InitAt`: the registers at `initialize`'s entry, and its return address. `initPre_now`: `initialize`'s precondition in
  the memory now, with the word INCOMPLETE (`lock_none`) or COMPLETE (`lock_some`), from the job's facts now
  (`RunJob`). No earlier memory is in it.
- `RetSlot`: the return address at the frame's base.
- `PastCall`: the call is past the initializer: at the claim, back in `absorb`, or in `initialize` right after
  `Once::call`.
- `RunAt2`: past the initializer, or right after the second load. `run_seg1`: the segment from `RunAt1`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)
open ProverAsm.Bus.X64.Coarsen (usize_known)
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 (b3Offset)

@[expose] public section

/-! ## Addresses -/

/-- The builder's `OnceLock`. -/
abbrev lockAt (m0 : MachineData) : BitVec 64 := off (frameAt m0 1344) 288

theorem lockAt_word (m0 : MachineData) : off (lockAt m0) 16 = lockWord m0 := add_ofNat_add _ _ _

theorem sub_toNat_of_le {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The stack of a function that `absorb` calls**, `Sr` bytes and the return address, is in the call's stack, and
holds no byte of `absorb`'s frame above the return address. -/
theorem callee_in {m d : MachineData} {Ss Sr : Nat} (h1 : Ss ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hS : Sr + Absorb.fsz ≤ Ss) (hd : rspOf d = frameBase m) {q : BitVec 64} (hq : scratchRet d Sr q) :
    scratchRet m Ss q ∧ ∀ j, 8 ≤ j → j < Absorb.fsz + 8 → q ≠ frameBase m + BitVec.ofNat 64 j := by
  have hf : Absorb.fsz = 16528 := rfl
  have e1 : (frameBase m).toNat = (rspOf m).toNat - Absorb.fsz := sub_toNat_of_le (by omega)
  have e2 : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - Absorb.fsz - Sr := by
    rw [hd, sub_toNat_of_le (by rw [e1]; omega), e1]
  have e3 : (rspOf m - BitVec.ofNat 64 Ss).toNat = (rspOf m).toNat - Ss := sub_toNat_of_le h1
  unfold scratchRet at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2] at hq
  refine ⟨(NativeRustcX64.Sym.inRange_iff (by rw [e3]; omega)).mpr (by rw [e3]; omega), fun j hj hj' e ↦ ?_⟩
  have e4 : (frameBase m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - Absorb.fsz + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, e1]
    omega
  rw [e, e4] at hq
  omega

/-- The 8 bytes at the frame's base are the call's stack. -/
theorem base_in {m : MachineData} {Ss : Nat} (hS : Absorb.fsz ≤ Ss) {q : BitVec 64} (hq : InRange (frameBase m) 8 q) :
    scratchRet m Ss q := by
  rw [ProverAsm.Runtime.eq_add_of_inRange hq]
  exact scratchRet_frame hS (Nat.lt_of_lt_of_le hq (by decide))

/-- A byte of `absorb`'s frame above the return address is not one of the 8 bytes at the base. -/
theorem frame_off_base (m : MachineData) {j : Nat} (h : 8 ≤ j) (h' : j < Absorb.fsz + 8) :
    ¬InRange (frameBase m) 8 (frameBase m + BitVec.ofNat 64 j) := fun hq ↦ by
  unfold InRange at hq
  rw [toNat_add_ofNat_sub _ (Nat.lt_trans h' (by decide))] at hq
  omega

/-- The return address depends on RSP and the 8 bytes there. -/
theorem retOf_congr {x y : MachineData} (hr : rspOf x = rspOf y)
    (hd : ∀ i < 8, x.dmem.get? (rspOf y + BitVec.ofNat 64 i) = y.dmem.get? (rspOf y + BitVec.ofNat 64 i)) :
    retOf x = retOf y := by
  unfold retOf
  rw [hr, loadInt_congr hd]

/-- **The return address at the frame's base in `d` is `x`**: a function that `absorb` called returns there. -/
def RetSlot (m : MachineData) (d : DataMem) (x : Int64) : Prop :=
  ∀ y : MachineData, rspOf y = frameBase m → y.dmem = d → retOf y = x

theorem RetSlot.mk_of {m y : MachineData} {x : Int64} (hr : rspOf y = frameBase m) (h : retOf y = x) :
    RetSlot m y.dmem x := fun z hz hd ↦
  (retOf_congr (hz.trans hr.symm) fun _ _ ↦ by rw [hd]).trans h

theorem RetSlot.of_mem {m : MachineData} {d d' : DataMem} {x : Int64} (h : RetSlot m d x)
    (hs : ∀ q, InRange (frameBase m) 8 q → d'.get? q = d.get? q) : RetSlot m d' x := fun y hy hd ↦ by
  rw [← h { y with dmem := d } hy rfl]
  refine retOf_congr rfl fun i hi ↦ ?_
  rw [hd]
  show d'.get? (rspOf y + _) = d.get? (rspOf y + _)
  rw [hy]
  exact hs _ (ProverAsm.Runtime.inRange_add hi)

/-! ## The states -/

/-- **The registers at `initialize`'s entry**, called by `absorb` in a call of the sink entered with `m`: RSP the
frame's base, RDI the builder's `OnceLock`, RSI the frame's slot with the blocks' count, the return address in
`absorb`. -/
structure InitAt [Host] (m0 m : MachineData) (ka : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = frameBase m
  rdi : reg d .rdi = lockAt m0
  rsi : reg d .rsi = frameBase m + BitVec.ofNat 64 24
  df : d.df = false
  ret : retOf d = Host.addrOf (ka + 295)

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i : Nat} {m : MachineData} {M M' : DataMem} {γ γ' : Ghost} {s s' : DataMem × (Claim → RLoc)}

/-- **The call is past the initializer**: `absorb` is at the claim (directive 83) or at the return of `initialize`
(295), or `initialize` is right after `Once::call`. -/
structure PastCall (rt : Runtime) (Ss : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (ka ki first : Nat)
    (xs : List K) (m : MachineData) (st : MachineState) : Prop where
  df : st.data.df = false
  frame : ClaimFrame rt Ss m0 pin cx ka first xs m st.data.regs.get64 st.data.dmem
  place : ((st.pc = Host.addrOf (ka + 83) ∨ st.pc = Host.addrOf (ka + 295)) ∧ rspOf st.data = frameBase m + 8#64) ∨
    (st.pc = Host.addrOf (ki + b3Offset) ∧ rspOf st.data = frameBase m - BitVec.ofNat 64 48 + 8#64 ∧
      RetSlot m st.data.dmem (Host.addrOf (ka + 295)))

/-- **`initialize` right after its load of the `Once` word**, which found `v` there. -/
structure AfterInit (rt : Runtime) (Ss : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (ka ki first : Nat)
    (xs : List K) (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (ki + 2)
  rax : reg st.data .rax = BitVec.ofNat 64 v
  init : InitAt m0 m ka st.data
  frame : ClaimFrame rt Ss m0 pin cx ka first xs m st.data.regs.get64 st.data.dmem

/-- **A call past the initializer, at a boundary**: the model has the flags allocated. -/
structure RunPast (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (γ : Ghost) (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop where
  job : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s
  idle : ¬Opens s c
  shut : on = none
  once : OnceDone (frameAt m0 1344) s.1
  past : PastCall rt Ss m0 pin cx ka ki (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m st

/-- **Boundary `2`**: the call is past the initializer, or right after the second load of the word. -/
def RunAt2 (rt : Runtime) (Ss : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (γ : Ghost) (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop :=
  RunPast rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s ∨
    (RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s ∧ ¬Opens s c ∧ on = none ∧
      ∃ v, (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) ∧ (v = 0 → OnceDone (frameAt m0 1344) s.1) ∧
        AfterInit rt Ss m0 pin cx ka ki (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m v st)

/-! ## Facts of the frame and of the job -/

theorem ClaimFrame.of_regs {ka first : Nat} {xs : List K} {rg rg' : Reg64 → BitVec 64} {d : DataMem}
    (h : ClaimFrame rt Ss m0 pin cx ka first xs m rg d) (hrg : ∀ r, calleeSaved r = true → rg' r = rg r) :
    ClaimFrame rt Ss m0 pin cx ka first xs m rg' d := by
  obtain ⟨σ₁, e, m1, s0, b, fp, g, h1, h2, hr, h3, h4, h5, h6⟩ := h
  exact ⟨σ₁, e, m1, s0, b, fp, g, h1, h2, hr, h3, h4, fun r hr' ↦ (hrg r hr').trans (h5 r hr'), h6⟩

/-- The frame is as before if its bytes above the return address are. -/
theorem ClaimFrame.of_frame {ka first : Nat} {xs : List K} {rg : Reg64 → BitVec 64} {d d' : DataMem}
    (h : ClaimFrame rt Ss m0 pin cx ka first xs m rg d) (hs : ∀ j, 8 ≤ j → j < Absorb.fsz + 8 →
      d'.get? (frameBase m + BitVec.ofNat 64 j) = d.get? (frameBase m + BitVec.ofNat 64 j)) :
    ClaimFrame rt Ss m0 pin cx ka first xs m rg d' := by
  obtain ⟨σ₁, e, m1, s0, b, fp, g, h1, h2, hr, h3, h4, h5, h6⟩ := h
  exact ⟨σ₁, e, m1, s0, b, fp, g, h1, h2, hr, h3, h4, h5, fun j hj hj' ↦ (hs j hj hj').trans (h6 j hj hj')⟩

/-- **The call's return address is the entry's.** It is the word above the frame, and `absorb`'s cut names it. -/
theorem ClaimFrame.ret {ka first : Nat} {xs : List K} {rg : Reg64 → BitVec 64} {d : DataMem}
    (h : ClaimFrame rt Ss m0 pin cx ka first xs m rg d) : RetKept m d := by
  obtain ⟨σ₁, e, m1, s0, b, fp, g, ht, -, hr, -, hA, -, hfr⟩ := h
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail ht :)
  have hb0 : (Absorb.cLd.envAt ka g s0.data).regions[0]? =
      some (rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8) := by
    rw [Absorb.rs3_regions (k := ka) hA rfl rfl (d := s0.data)]
    rfl
  have hu := usize_known hA.m hA.m hb0 (off := Absorb.fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
  have hu' := ProverAsm.Bus.X64.UsizeAt.of_eq (d' := d) hu fun j hj ↦ by
    rw [hrsp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (Nat.le_trans (by decide) (Nat.le_add_right _ _)) (by omega)
  rw [BitVec.sub_add_cancel, hrsp] at hu'
  have hw : NativeRustcX64.word d (rspOf m) = g 16 := by
    rw [ProverAsm.Bus.X64.word_of_usizeAt hu', BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have h1 : g 16 = NativeRustcX64.word m1.dmem (rspOf m1) := hA.fixed.ret
  rw [hrsp, show m1.dmem = e from ht.1] at h1
  exact (hw.trans h1).trans hr

/-- **The call's rows are one block** of the context's rows. -/
theorem RunJob.rows (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) :
    0 < cx.lh.rowBytes ∧ 8 * (callRows cx m0 msg pin w i).length = 2 ^ cx.sh.b * cx.lh.rowBytes := by
  obtain ⟨M1, ⟨⟨-, d0, x, hR, -⟩, -⟩, -⟩ := hJ.rep.model
  obtain ⟨hxs, -⟩ := id hJ.pre
  have h1 := rowBlock_readP hs.pre hs.ctx hR hxs
  rwa [(repP_shape hR).1] at h1

/-- **What `absorb`'s frame has for the initializer**: the builder is in R15, and the slot at 24 holds the blocks'
count. -/
theorem ClaimFrame.facts {ka first : Nat} {xs : List K} {rg : Reg64 → BitVec 64} {d : DataMem}
    (h : ClaimFrame rt Ss m0 pin cx ka first xs m rg d) (h0 : 0 < cx.lh.rowBytes)
    (hlen : 8 * xs.length = 2 ^ cx.sh.b * cx.lh.rowBytes) :
    rg .r15 = frameAt m0 1344 ∧ UsizeAt d (frameBase m + BitVec.ofNat 64 24) cx.G0 := by
  obtain ⟨σ₁, e, m1, s0, b, fp, g, ht, hr1, -, ⟨hbl, -, hbn⟩, hA, hreg, hfr⟩ := h
  obtain ⟨-, -, hsh, hbk, -⟩ := hA.p
  have h25 : (g 25).toNat = cx.sh.b := blockLog_of hsh hbk (by rw [hbl]; exact h0) (by rw [hbl]; exact hlen)
  have h24 : (g 24).toNat = cx.G0 := by
    rw [hbk.2.2.2.2, h25, hbn, Nat.shiftRight_eq_div_pow, ← G0_mul cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hrs := Absorb.rs3_regions (k := ka) hA rfl rfl (d := s0.data)
  have hb0 : (Absorb.cLd.envAt ka g s0.data).regions[0]? =
      some (rspOf m1 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8) := by rw [hrs]; rfl
  have hb1 : (Absorb.cLd.envAt ka g s0.data).regions[1]? = some (reg m1 .rdi, 328) := by rw [hrs]; rfl
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail ht :)
  refine ⟨?_, ?_⟩
  · exact (hreg .r15 rfl).trans ((((hA.m.regs .r15 (.ptr 1 0) (by decide +kernel)).trans (eval_ptr hb1 0)).trans
      (BitVec.add_zero _)).trans hr1)
  · have hu := usize_known hA.m hA.m hb0 (off := 24) (v := .var 24) (by decide) (by decide) (fun _ _ ↦ rfl)
    rw [hrsp] at hu
    have hu' : UsizeAt d (frameBase m + BitVec.ofNat 64 24) (g 24).toNat :=
      ProverAsm.Bus.X64.UsizeAt.of_eq hu fun j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfr _ (by omega) (Nat.lt_of_lt_of_le (m := 32) (by omega) (by decide))
    rwa [h24] at hu'

/-- The builder's `Once` word does not wrap around. -/
theorem lockWord_noWrap (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) : NoWrap (lockWord m0) 4 := by
  show NoWrap (off (off (rspOf m0) 1344) 304) 4
  rw [show off (off (rspOf m0) 1344) 304 = frameAt m0 1648 from add_ofNat_add _ _ _]
  exact noWrap_slot h (by decide) (by decide)

/-- The numbers of the call's stack. -/
theorem RunJob.nums (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s) :
    Ss ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (∀ q, scratchRet m Ss q → (M.get? q).isSome) :=
  ⟨hJ.call.1.1.1, hJ.call.1.1.2.1, fun _ hq ↦ mapped_of_scratchRet (m := { m with dmem := M }) hJ.call.1.1 hq⟩

/-- The call of the sink in the memory now, the word INCOMPLETE or COMPLETE, meets the sink's precondition. -/
theorem RunJob.callPre (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hC : RunClosed cx σ0 T sc lanes m0 pin a w M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) :
    Sink.SinkCallPre rt Ss (keepSink m0) (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
        (merkleHeap (frameAt m0 1344)) γ.rt cx.sh.b (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
        { m with dmem := M } ∧
      ClaimImage σ0 T sc lanes m0 pin Ss γ.rt (callRows cx m0 msg pin w i) (startSlot m0) { m with dmem := M } := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hpre := readCallPre_of_prep (m := { m with dmem := M }) hs.pre hs.stack hps hs.place hJ.call hJ.fresh hC.rep.1
    hJ.pre hJ.notDone hJ.fits
  have hpM := sinkCallPre_sub (readHeap_sub (lanes := lanes) (m0 := m0) (pin := pin)) hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, hHl, -⟩ := id hJ.call
  exact ⟨hpM, claimImage_of_readP hs.pre hs.image hpM fun r hr ↦ hHl r (List.mem_append_right _ hr)⟩

omit [Host] in
/-- With the word INCOMPLETE the `OnceLock` holds no flags. -/
theorem lock_none (hw : WordAt M (lockWord m0) 4 3) : OnceLockAt M (lockAt m0) none := by
  show WordAt M (off (lockAt m0) 16) 4 3
  rw [lockAt_word]
  exact hw

/-- **With the word COMPLETE the `OnceLock` holds the job's flags.** -/
theorem lock_some (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hC : RunClosed cx σ0 T sc lanes m0 pin a w M γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) (hw : WordAt M (lockWord m0) 4 0) :
    OnceLockAt M (lockAt m0) (some (flagsPtr (frameAt m0 1344) M, flagsLen (frameAt m0 1344) M)) := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  obtain ⟨hpM, hI⟩ := hJ.callPre hC hs
  have hrdi : reg m .rdi = frameAt m0 296 := hpM.2.1
  have hword : NativeRustcX64.word M (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  obtain ⟨d0, x, -, -, hA⟩ := apreW_of_sinkCallP hs.pre hs.stack hps hs.ctx hpM hI
  let m1 : MachineData := { m with regs := m.regs.set64 .rdi (NativeRustcX64.word M (reg m .rdi)), dmem := M }
  have hr1 : reg m1 .rdi = NativeRustcX64.word M (reg m .rdi) := by
    show (m.regs.set64 .rdi (NativeRustcX64.word M (reg m .rdi))).get64 .rdi = _
    exact get64_set64_self _ _ _
  have hA1 : AbsorbPreW rt Ss lanes γ.rt x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) M)
      (flagsDone (frameAt m0 1344) M) (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m1 :=
    hA m1 ⟨rfl, rfl, hr1, fun r hr ↦ get64_set64_ne _ _ (Ne.symm hr)⟩
  rw [flagsOf_done (show OnceDone (frameAt m0 1344) M from hw.2)] at hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlast⟩ := Absorb.apre_b hA1
  obtain ⟨-, u1, u2, hmap⟩ := hlast
  rw [hr1, hword] at u1 u2
  refine ⟨?_, u1, ?_, hmap⟩
  · rw [lockAt_word]
    exact hw
  · rw [show off (lockAt m0) 8 = off (frameAt m0 1344) 296 from add_ofNat_add _ _ _]
    exact u2

/-- **`initialize`'s precondition in the memory now**, `Sr` bytes of stack for it, for the `OnceLock` as it is there. -/
theorem initPre_now {Sr ka : Nat} {d : MachineData}
    (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m d.dmem γ s)
    (hC : RunClosed cx σ0 T sc lanes m0 pin a w d.dmem γ s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a) (hSr : Sr + Absorb.fsz ≤ Ss)
    (hI : InitAt m0 m ka d) (hcnt : UsizeAt d.dmem (frameBase m + BitVec.ofNat 64 24) cx.G0)
    {fp : Option (BitVec 64 × Nat)} (hol : OnceLockAt d.dmem (lockAt m0) fp) :
    OnceInitPre rt Sr γ.rt cx.G0 fp d := by
  obtain ⟨hpM, hIm⟩ := hJ.callPre hC hs
  obtain ⟨hrt, -, -, -, -, -, hal, hsJ, hJo, -⟩ := id hJ.call
  obtain ⟨h1, h2, hmq⟩ := hJ.nums
  have hal : (rspOf m).toNat % 16 = 8 := hal
  have hown : ∀ q, scratchRet m Ss q → ¬ γ.rt.own q := hrt.2.2.2.1
  have hgot : GotOffStack m Ss := hrt.2.2.2.2.2
  have hin := fun q (hq : scratchRet d Sr q) ↦ callee_in h1 h2 hSr hI.rsp hq
  have hf : Absorb.fsz = 16528 := rfl
  have e1 : (frameBase m).toNat = (rspOf m).toNat - Absorb.fsz := sub_toNat_of_le (by omega)
  have hInv : MerkleInv (frameAt m0 1344) pin.np pin.up _ _ _ _ _ _ _ d.dmem := hpM.2.2.2.2.2.1
  -- the bytes of the three regions
  have sJ : ∀ q, readJ m0 lanes pin q → Safe γ.rt d Sr q := fun q hq ↦
    ⟨fun h ↦ hsJ q (hin q h).1 hq, (hJo q hq).1, (hJo q hq).2⟩
  have eL : ∀ j, lockAt m0 + BitVec.ofNat 64 j = frameAt m0 1344 + BitVec.ofNat 64 (288 + j) :=
    fun j ↦ add_ofNat_add _ _ _
  have jL : ∀ j < 24, readJ m0 lanes pin (lockAt m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [eL]
    exact readJ_header _ (by unfold mbBytes; omega)
  have eF : ∀ j, frameBase m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j = frameBase m + BitVec.ofNat 64 (24 + j) :=
    fun j ↦ add_ofNat_add _ _ _
  have qF : ∀ j < 8, scratchRet m Ss (frameBase m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [eF]
    exact scratchRet_frame hs.frame (by omega)
  have sF : ∀ j < 8, Safe γ.rt d Sr (frameBase m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) := fun j hj ↦
    ⟨fun h ↦ (hin _ h).2 (24 + j) (by omega) (by omega) (eF j), hown _ (qF j hj), fun l hl k hk hq ↦
      hgot l hl k hk (by rw [eq_of_sub_lt_one hq]; exact qF j hj)⟩
  obtain ⟨-, hVn, hVs⟩ := hIm.tab (claimOnceSlot.1, startSlot m0) (List.mem_append_right _ List.mem_cons_self)
  have hVn : NoWrap claimOnceSlot.1 (startSlot m0).length := hVn
  rw [hIm.sbl] at hVn
  have qV : ∀ j < 8, Safe γ.rt { m with dmem := d.dmem } Ss (claimOnceSlot.1 + BitVec.ofNat 64 j) := fun j hj ↦
    (hVs _ (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_eq hj hIm.sbl.symm))).2.2.1
  have sV : ∀ j < 8, Safe γ.rt d Sr (claimOnceSlot.1 + BitVec.ofNat 64 j) := fun j hj ↦
    ⟨fun h ↦ (qV j hj).1 (hin _ h).1, (qV j hj).2.1, (qV j hj).2.2⟩
  -- the regions
  have hnwH : NoWrap (frameAt m0 1344) 328 := noWrap_slot hs.pre (by decide) (by decide)
  have eLn : (lockAt m0).toNat = (frameAt m0 1344).toNat + 288 := by
    unfold NoWrap at hnwH
    show (frameAt m0 1344 + BitVec.ofNat 64 288).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have nL : NoWrap (lockAt m0) 24 := by
    unfold NoWrap at hnwH ⊢
    omega
  have nF : NoWrap (frameBase m + BitVec.ofNat 64 24) 8 := by
    unfold NoWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, e1]
    omega
  have rL := region_of_safe (by decide) nL fun j hj ↦ sJ _ (jL j hj)
  have rF := region_of_safe (by decide) nF sF
  have rV := region_of_safe (by decide) hVn sV
  have aLF : Apart (lockAt m0) 24 (frameBase m + BitVec.ofNat 64 24) 8 :=
    apart_of_bytes (P := fun q ↦ ¬scratchRet m Ss q) (by decide) (by decide)
      (fun j hj h ↦ hsJ _ h (jL j hj)) fun j hj h ↦ h (qF j hj)
  have aFV : Apart (frameBase m + BitVec.ofNat 64 24) 8 claimOnceSlot.1 8 :=
    apart_of_bytes (P := scratchRet m Ss) (by decide) (by decide) qF fun j hj ↦ (qV j hj).1
  have aHV : Apart (frameAt m0 1344) 328 claimOnceSlot.1 (startSlot m0).length :=
    hIm.tabB (frameAt m0 1344, mbBytes) List.mem_cons_self (claimOnceSlot.1, startSlot m0)
      (List.mem_append_right _ List.mem_cons_self)
  rw [hIm.sbl] at aHV
  have aLV : Apart (lockAt m0) 24 claimOnceSlot.1 8 := by
    unfold Apart at aHV ⊢
    omega
  obtain ⟨⟨⟨he1, he2, he3⟩, hea⟩, heo⟩ := hIm.errno
  refine ⟨⟨⟨?_, ?_, fun j hj ↦ hmq _ (hin _ (ProverAsm.Runtime.inRange_add hj)).1⟩, hrt.2.1, hrt.2.2.1,
    fun q hq ↦ hown q (hin q hq).1, hrt.2.2.2.2.1, fun l hl k hk hq ↦ hgot l hl k hk (hin _ hq).1⟩, hI.df, ?_, ?_, ?_,
    hIm.vt, ?_, ?_, Nat.two_pow_pos _, ⟨he1, he2, fun j hj h ↦ he3 j hj (hin _ h).1⟩, ?_⟩
  · rw [hI.rsp, e1]
    omega
  · rw [hI.rsp, e1]
    omega
  · rw [hI.rsp, e1]
    omega
  · rw [hI.rdi]
    intro j hj
    rw [eL]
    exact hInv.mapped_hdr _ (by unfold mbBytes; omega)
  · rw [hI.rdi]
    exact hol
  · rw [hI.rdi, hI.rsi]
    refine ⟨fun r hr ↦ ?_, .cons (fun r hr ↦ ?_) (.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact rL
      · exact rF
      · exact rV
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact aLF
      · exact aLV
    · rw [List.mem_singleton] at hr
      subst hr
      exact aFV
  · rw [hI.rsi]
    exact hcnt
  · rw [hI.rdi, show off (lockAt m0) 16 = off (frameAt m0 1344) 304 from add_ofNat_add _ _ _]
    exact hea

/-! ## The segment -/

/-- **The segment from boundary `1`.** If the first load found `0`, it ends at the claim. Else `absorb` calls
`initialize`, and the segment ends in its load of the word. The model takes no step. The code reads and writes the
call's stack; the load reads the word alone. -/
theorem run_seg1 {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (h1 : RunAt1 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    {rt' rt₁ : Runtime} {tb : BitVec 64} {Rd oR oW held Sh : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} (hRd : ∀ q, scratchRet m Ss q → Rd q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q)
    (hG : ∀ s', RunAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on s' s →
      ClaimMove c.worker γ γ st.data.dmem s'.data.dmem (scratchRet m Ss) → G (fun _ ↦ False) on s') :
    Eventually (RunStepIn Host.exe rt' Rd (scratchRet m Ss))
      (fun st₁ ↦ Stp st₁ ∨ SegEnd Host.exe rt₁ tb on Rd (scratchRet m Ss) oR oW held Sh Stp st₁ G) st := by
  obtain ⟨v, hv, hv0, hL⟩ := h1.load
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (ka + 81) := hL.pc
  subst hpc
  have hrsp : rspOf d = frameBase m + 8#64 := hL.rsp
  have hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m d.dmem γ s := h1.job
  obtain ⟨n1, n2, hmq⟩ := hJ.nums
  have hfS := hs.frame
  have hf : Absorb.fsz = 16528 := rfl
  have e1 : (frameBase m).toNat = (rspOf m).toNat - Absorb.fsz := sub_toNat_of_le (by omega)
  have e0 : rspOf d - 8#64 = frameBase m := by
    rw [hrsp]
    exact BitVec.add_sub_cancel _ _
  have hin8 : ∀ q, InRange (frameBase m) 8 q → scratchRet m Ss q := fun q hq ↦ base_in hs.frame hq
  have hrun := Absorb.claim_test hpa (m := d) (by
      rw [hrsp, BitVec.toNat_add, e1, show (8#64).toNat = 8 from rfl]
      omega) (by
      rw [e0]
      exact fun j hj ↦ hmq _ (hin8 _ (ProverAsm.Runtime.inRange_add hj))) hv hL.rax
  rw [e0] at hrun
  refine (run_writes (hrun.of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (hin8 q hq)) hin8 h)))).monoR fun st₁ ⟨hst, hso⟩ ↦ .inr ?_
  have hso : SameOutside d.dmem st₁.data.dmem (scratchRet m Ss) := hso
  rcases hst with ⟨h0, hpc, hd, hdf, hreg⟩ | ⟨-, hE⟩
  · -- the load found `0`
    refine .inl (hG st₁ (.inl ?_) (claimMove_same hso (fun q hq _ ↦ hmq q hq)
      (by rw [hd]; exact Kept.toRel fun _ hq ↦ hq)))
    exact
      { job := by rw [hd]; exact hJ
        idle := h1.idle
        shut := h1.shut
        once := hv0 h0
        past :=
          { df := hdf.trans hL.df
            frame := by rw [hd]; exact hL.frame.of_regs fun r _ ↦ hreg r
            place := .inl ⟨.inl hpc, (hreg .rsp).trans hrsp⟩ } }
  · -- `initialize` and its load
    obtain ⟨d1, pc1⟩ := st₁
    have hpc1 : pc1 = Kraken.label! onceInitLabel := hE.pc
    subst hpc1
    have hk : KeptRel (rtRel γ.rt.own) d.dmem d1.dmem := Kept.toRel hE.kept
    have hJ1 := hJ.stack hso hk
    obtain ⟨hr0, hlen⟩ := hJ.rows hs
    have h15 : reg d .r15 = frameAt m0 1344 := (hL.frame.facts hr0 hlen).1
    have hI : InitAt m0 m ka d1 :=
      { rsp := hE.rsp.trans e0
        rdi := by
          have h := hE.rdi
          rw [h15] at h
          exact h
        rsi := by
          refine hE.rsi.trans ?_
          rw [hrsp, BitVec.add_assoc]
          exact congrArg (fun x ↦ frameBase m + x) (by decide)
        df := hE.df.trans hL.df
        ret := hE.ret }
    have hfr1 : ClaimFrame rt Ss m0 pin cx ka (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m
        d1.regs.get64 d1.dmem :=
      (hL.frame.of_regs fun r hr ↦ hE.saved r hr).of_frame fun j hj hj' ↦
        hE.same _ (by rw [e0]; exact frame_off_base m hj hj')
    have hW : off (reg d1 .rdi) 16 = lockWord m0 := by rw [hI.rdi]; exact lockAt_word m0
    obtain ⟨v2, hv2, hv20, hw2⟩ := hJ1.rep.value
    obtain ⟨hat, hstep⟩ := OnceInit.init_load hpi (m0 := d1) (v := v2) (by rw [hW]; exact hw2)
      (by rw [hW]; exact lockWord_noWrap hs.pre)
    rw [hW] at hat hstep
    refine .inr (.inl ⟨(lockWord m0, 4), lockWord_aligned hs.pre, hsh, hat, .inr ?_⟩)
    refine allIn_mono (fun q hq ↦ .inr hq) (fun _ hq ↦ hq.elim) (fun s' ⟨hpc', hd', hdf', hax', hreg'⟩ ↦
      hG s' (.inr ?_) (by rw [hd']; exact claimMove_same hso (fun q hq _ ↦ hmq q hq) hk)) _ hstep
    refine ⟨by rw [hd']; exact hJ1, h1.idle, h1.shut, v2, hv2, hv20, ?_⟩
    have hrs' : rspOf s'.data = rspOf d1 := hreg' .rsp (by decide)
    exact
      { pc := hpc'
        rax := hax'
        init :=
          { rsp := hrs'.trans hI.rsp
            rdi := (hreg' .rdi (by decide)).trans hI.rdi
            rsi := (hreg' .rsi (by decide)).trans hI.rsi
            df := hdf'.trans hI.df
            ret := (retOf_congr hrs' fun _ _ ↦ by rw [hd']).trans hI.ret }
        frame := by
          rw [hd']
          exact hfr1.of_regs fun r hr ↦ hreg' r (by rintro rfl; cases hr) }

/-! ## `stable` -/

theorem PastCall.of_mem {ka ki first : Nat} {xs : List K} {st : MachineState}
    (h : PastCall rt Ss m0 pin cx ka ki first xs m st) (hS : Absorb.fsz ≤ Ss)
    (hs : ∀ q, scratchRet m Ss q → M'.get? q = st.data.dmem.get? q) :
    PastCall rt Ss m0 pin cx ka ki first xs m ⟨{ st.data with dmem := M' }, st.pc⟩ where
  df := h.df
  frame := h.frame.of_mem hS hs
  place := h.place.imp (fun h ↦ h) fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.of_mem fun q hq ↦ hs q (base_in hS hq)⟩

/-- **The field `stable` for a call past the initializer.** -/
theorem RunPast.stable {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (h1 : RunPast rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (h : OtherMove rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s M' γ' s') :
    RunPast rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  have hloc := otherSteps_loc h.step
  refine ⟨h1.job.other hs h, ?_, h1.shut, otherStep_once hs h.step h1.once,
    h1.past.of_mem hs.frame fun q hq ↦ h.same q (.inl hq)⟩
  unfold Opens
  rw [hloc]
  exact h1.idle

/-- **The field `stable` at boundary `2`.** -/
theorem RunAt2.stable {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (h2 : RunAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (h : OtherMove rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s M' γ' s') :
    RunAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  rcases h2 with h2 | ⟨hJ, hidle, hon, v, hv, hv0, hA⟩
  · exact .inl (h2.stable hs h)
  have hloc := otherSteps_loc h.step
  have hsame := fun q (hq : scratchRet m Ss q) ↦ h.same q (.inl hq)
  refine .inr ⟨hJ.other hs h, ?_, hon, v, hv, fun e ↦ otherStep_once hs h.step (hv0 e), ?_⟩
  · unfold Opens
    rw [hloc]
    exact hidle
  · exact
      { pc := hA.pc
        rax := hA.rax
        init :=
          { rsp := hA.init.rsp
            rdi := hA.init.rdi
            rsi := hA.init.rsi
            df := hA.init.df
            ret := (retOf_congr (x := { st.data with dmem := M' }) (y := st.data) rfl fun j hj ↦ hsame _ (by
              rw [hA.init.rsp]
              exact base_in hs.frame (ProverAsm.Runtime.inRange_add hj))).trans hA.init.ret }
        frame := hA.frame.of_mem hs.frame hsame }

end

end

#guard_axioms ClaimFrame.ret
#guard_axioms ClaimFrame.facts
#guard_axioms lock_some
#guard_axioms initPre_now
#guard_axioms run_seg1
#guard_axioms RunAt2.stable

end ProverAsm.Commit.X64.Keep
