module

public import ProverAsm.Commit.X64.Keep.RunInit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# A sink call at `Once::call`: it begins the initializer, finds the flags, or waits

`initialize` tests the value of its load. `0` returns to `absorb`. Each other value calls `Once::call`, and the word
there can be another one than the load found.

- `RunJob.begin`: the job's part of a boundary after the begin of the call. The model's step is the opener's
  (`RunStep.opens`).
- `OpenCall`: the machine's record of the open call, from the memories when it began: `initialize`'s state, the state at
  `Once::call`, and the closure's entry. It says nothing of the memory now.
- `RunAt3`: the call is past the initializer, or at the closure's entry with the call open, its stack as at that entry.
- `run_seg2`: the segment from `RunAt2`. With the word INCOMPLETE it ends in `SegEnd`'s begin, with the word COMPLETE in
  its return at once, and with the word RUNNING the claim waits. The model's step is the begin, which does nothing when
  the flags are allocated.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 (b3Offset)

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat} {c : Claim}
  {i : Nat} {m : MachineData} {M M' : DataMem} {γ γ' : Ghost} {s s' : DataMem × (Claim → RLoc)}

/-- The `Once` word's bytes are the job's. -/
theorem lockWord_job {q : BitVec 64} (hq : InRange (lockWord m0) 4 q) : readJ m0 lanes pin q :=
  readJ_hdr (hdr_of_sub (o := mbOnce) (n := 4) (by decide) hq)

omit [Host] in
/-- While the word is RUNNING the header names no flags. -/
theorem heap_running (hr : OnceRunning M (lockWord m0)) : merkleHeap (frameAt m0 1344) M = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun b hb ↦ ?_
  have h0 : OnceDone (frameAt m0 1344) M := (mem_merkleHeap_iff.mp hb).1
  obtain ⟨u, hu0, -, hwu⟩ := hr.word
  exact absurd (hwu.2.symm.trans h0) (Nat.ne_of_gt hu0)

/-- No byte of the call's rows is on its stack, the job's or the runtime's. -/
theorem RunJob.rows_off (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s) {q : BitVec 64}
    (hq : InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q) :
    ¬scratchRet m Ss q ∧ ¬readJ m0 lanes pin q ∧ ¬γ.rt.own q := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, hoff, hrown, -, hrJ, -⟩ := id hJ.call
  have h1 := hrown _ hq
  have h2 := hrJ _ hq
  unfold off at h1 h2
  rw [← ProverAsm.Runtime.eq_add_of_inRange hq] at h1 h2
  exact ⟨ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (m := { m with dmem := M }) hrt.1 hoff hq, h2, h1⟩

/-- No byte of the call's stack is the job's or the runtime's. -/
theorem RunJob.stack_off (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s) {q : BitVec 64}
    (hq : scratchRet m Ss q) : ¬readJ m0 lanes pin q ∧ ¬γ.rt.own q := by
  obtain ⟨hrt, -, -, -, -, -, -, hsJ, -⟩ := id hJ.call
  exact ⟨hsJ q hq, hrt.2.2.2.1 q hq⟩

/-- **The job's part of a boundary after the begin**: the word was INCOMPLETE and is RUNNING, and memory changed only
there and on the call's stack. Claim `c` is then the model's opener. -/
theorem RunJob.begin (hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M γ s)
    (hw : WordAt M (lockWord m0) 4 3)
    (hs : SameOutside M M' fun q ↦ scratchRet m Ss q ∨ InRange (lockWord m0) 4 q) (hk : Kept M M')
    (hrt' : ProverAsm.Runtime.RtAt rt γ.rt M') (hr : OnceRunning M' (lockWord m0)) :
    RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m M' γ
        (liftStep c (RunStep.fn (frameAt m0 1344) .opens) s) ∧
      Opens (liftStep c (RunStep.fn (frameAt m0 1344) .opens) s) c := by
  have hC := hJ.rep.closed (.inl hw)
  have ho : ¬OnceDone (frameAt m0 1344) s.1 := fun ho ↦ by
    have h0 : OnceDone (frameAt m0 1344) M := (samePRep_once (J := readJ m0 lanes pin) readJ_header hC.rep.1).mpr ho
    exact absurd (hw.2.symm.trans h0) (by decide)
  have hrep := hJ.rep.begin hw ⟨hrt', hJ.rep.1.2⟩ hr
    (fun q hq hn ↦ hs q fun h ↦ h.elim (fun h ↦ (hJ.stack_off h).1 hq) hn) c
  rw [opens_cold ho] at hrep ⊢
  obtain ⟨hrt, -, -, -, -, -, -, -, hJo, hHl, -⟩ := id hJ.call
  have hnone := heap_running hr
  have htail : ∀ b ∈ readHeap lanes m0 pin M', b ∈ readHeap lanes m0 pin M := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · rw [hnone] at hb
      cases hb
    · exact List.mem_append_right _ hb
  refine ⟨?_, by unfold Opens; simp only [↓reduceIte]⟩
  exact
    { claim := hJ.claim
      lo := hJ.lo
      hi := hJ.hi
      call := sinkCallAt_change (m := { m with dmem := M }) (M' := M') hJ.call
        (fun q hq ↦ hk q (mapped_of_scratchRet (m := { m with dmem := M }) hrt.1 hq))
        (fun q hq ↦ hs q fun h ↦ h.elim (hJ.rows_off hq).1 fun h ↦ (hJ.rows_off hq).2.1 (lockWord_job h)) hrt'
        (fun b hb ↦ hHl b (htail b hb))
        (fun q hq ↦ hq.elim (fun h ↦ (hJ.stack_off h).2) fun h ↦ h.elim (fun h ↦ (hJ.rows_off h).2.2) fun h ↦
          (hJo q h).1) fun b hb ↦ .inl (htail b hb)
      fresh := by
        rintro q (hq | hq | ⟨_, hi, -⟩)
        · exact hJ.fresh q (.inl hq)
        · refine hJ.fresh q (.inr (.inl ?_))
          cases he : M.get? q with
          | none => rfl
          | some _ => exact absurd (hk q (by rw [he]; rfl)) (not_isSome hq)
        · exact absurd hi (Nat.not_lt_zero _)
      rep := hrep
      bl := by simp only [↓reduceIte]; exact hJ.bl
      pre := hJ.pre
      notDone := hJ.notDone
      fits := hJ.fits }

/-- **The call `o` of `Once::call` that this claim opened**, in the memories when it began: `initialize`'s state `mi`
with its precondition, the state `o.m` at `Once::call`, and the closure's entry `o.m1`, where the closure's precondition
held, `absorb`'s frame was as at its load of the word, and `initialize`'s return address was in place. -/
structure OpenCall (rt : Runtime) (Ss Sc : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (ka ki first : Nat)
    (xs : List K) (m : MachineData) (o : OnceRun) : Prop where
  size : o.S = Sc + Once.closureFrame
  word : reg o.m .rdi = lockWord m0
  began : ∃ (mi : MachineData) (σ₂ : RtState), OnceInitPre rt (OnceInit.initStack Sc) σ₂ cx.G0 none mi ∧
    InitAt m0 m ka mi ∧ OnceInit.AtCall mi o.m ∧ retOf o.m = Host.addrOf (ki + b3Offset) ∧
    OnceCallback rt (Sc + Once.closureFrame) σ₂ o.m o.m1 ∧
    Once.ClosurePre rt Sc σ₂ (off (stackBelow mi 48) 24) (reg mi .rsi) (reg mi .rdi) cx.G0 o.m1 ∧
    ClaimFrame rt Ss m0 pin cx ka first xs m mi.regs.get64 o.m1.dmem ∧
    RetSlot m o.m1.dmem (Host.addrOf (ka + 295))

/-- **Boundary `3`**: the call is past the initializer, or it is the opener, at the closure's entry. -/
def RunAt3 (rt : Runtime) (Ss Sc : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (γ : Ghost) (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop :=
  RunPast rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s ∨
    ∃ o, on = some o ∧ RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s ∧ Opens s c ∧
      OpenCall rt Ss Sc m0 pin cx ka ki (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m o ∧
      st = ⟨{ o.m1 with dmem := st.data.dmem }, Kraken.label! claimOnceClosureLabel⟩ ∧
      ∀ q, scratchRet m Ss q → st.data.dmem.get? q = o.m1.dmem.get? q

/-- **The segment from boundary `2`.** The model's step is the begin (`RunStep.opens`), in each case: if the flags are
allocated it does nothing.

- `hRd`: the reads are the call's stack and the vtable's word. The writes are the call's stack.
- `hsh`, `hquiet`: the word is shared, no other claim has it in its write set, and with the word INCOMPLETE no other
  claim reads it.
- `hh`: what `CodeSteps.seg` says of each other claim that has taken a step (`RunRep.held_of_running`). -/
theorem run_seg2 {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (h2 : RunAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hSc : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    {rt' : Runtime} {tb : BitVec 64} {Rd oR oW held Sh : BitVec 64 → Prop}
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hRd : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet m Ss q → Rd q)
    (hsh : ∀ q, InRange (lockWord m0) 4 q → Sh q ∧ ¬oW q)
    (hquiet : WordAt st.data.dmem (lockWord m0) 4 3 → ∀ q, InRange (lockWord m0) 4 q → ¬oR q)
    (hh : ∀ c', s.2 c' ≠ runL0 c' → c' = c ∨ ¬Opens s c' ∨
      ∃ on', OnLink m0 s c' on' ∧ ∀ o, on' = some o → held (reg o.m .rdi))
    (hG : ∀ on' s', RunAt3 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on' s'
        (liftStep c (RunStep.fn (frameAt m0 1344) .opens) s) →
      ClaimMove c.worker γ γ st.data.dmem s'.data.dmem (fun q ↦ scratchRet m Ss q ∨ InRange (lockWord m0) 4 q) →
      G (fun _ ↦ False) on' s') :
    Eventually (RunStepIn Host.exe rt' Rd (scratchRet m Ss))
      (fun st₁ ↦ Stp st₁ ∨
        SegEnd Host.exe (rt.at γ.rt) tb on Rd (scratchRet m Ss) oR oW held Sh Stp st₁ G) st := by
  rcases h2 with hP | ⟨hJ, hidle, hon, v, hv, hv0, hA⟩
  · -- past the initializer
    refine .done _ (.inr (.inl (hG on st (.inl ?_) claimMove_refl)))
    rw [opens_done hP.once]
    exact hP
  subst hon
  obtain ⟨d, pc⟩ := st
  have hpc0 : pc = Host.addrOf (ki + 2) := hA.pc
  subst hpc0
  have hJ : RunJob rt Ss σ0 T sc lanes m0 msg pin cx a w c i m d.dmem γ s := hJ
  have hI : InitAt m0 m ka d := hA.init
  have hF : ClaimFrame rt Ss m0 pin cx ka (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i) m
      d.regs.get64 d.dmem := hA.frame
  obtain ⟨n1, n2, hmq⟩ := hJ.nums
  have hf : Absorb.fsz = 16528 := rfl
  have hi : OnceInit.initStack Sc = Sc + 192 := rfl
  have e1 : (rspOf d).toNat = (rspOf m).toNat - Absorb.fsz := by rw [hI.rsp]; exact sub_toNat_of_le (by omega)
  have hin48 : ∀ q, scratchRet d 48 q → scratchRet m Ss q :=
    fun q hq ↦ (callee_in n1 n2 (by omega) hI.rsp hq).1
  have hinS : ∀ q, scratchRet d (OnceInit.initStack Sc) q → scratchRet m Ss q :=
    fun q hq ↦ (callee_in n1 n2 hSc hI.rsp hq).1
  have hrun := OnceInit.init_test hpi (m := d)
    ⟨by omega, by omega, fun j hj ↦ hmq _ (hin48 _ (ProverAsm.Runtime.inRange_add hj))⟩ hI.df hv hA.rax
  refine (run_writes (hrun.of_imp fun _ _ h ↦ .inl (step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (.inr (hin48 q hq))) hin48 h)))).monoR fun st₁ ⟨hst, hso⟩ ↦ .inr ?_
  have hso : SameOutside d.dmem st₁.data.dmem (scratchRet m Ss) := hso
  rcases hst with ⟨h0, hpc, hrsp, hsv, hdf, hd⟩ | ⟨-, ha, hpc, hret⟩
  · -- the load found `0`: `initialize` returns
    refine .inl (hG none st₁ (.inl ?_) ((claimMove_same hso (fun q hq _ ↦ hmq q hq)
      (by rw [hd]; exact Kept.toRel fun _ h ↦ h)).mono fun _ ↦ .inl))
    rw [opens_done (hv0 h0)]
    exact
      { job := by rw [hd]; exact hJ
        idle := hidle
        shut := rfl
        once := hv0 h0
        past :=
          { df := hdf
            frame := by rw [hd]; exact hF.of_regs hsv
            place := .inl ⟨.inr (hpc.trans hI.ret), hrsp.trans (congrArg (· + 8#64) hI.rsp)⟩ } }
  -- at `Once::call`
  obtain ⟨hr0, hlen⟩ := hJ.rows hs
  have hcnt := (hF.facts hr0 hlen).2
  have hW : off (reg d .rdi) 16 = lockWord m0 := by rw [hI.rdi]; exact lockAt_word m0
  have hW1 : reg st₁.data .rdi = lockWord m0 := ha.rdi.trans hW
  have hwr : ∀ q, InRange (reg st₁.data .rdi) 4 q → Sh q ∧ ¬oW q := fun q hq ↦ hsh q (by rwa [hW1] at hq)
  have hRd' : ∀ q, InRange claimOnceSlot.1 8 q ∨ scratchRet d (OnceInit.initStack Sc) q → Rd q :=
    fun q hq ↦ hRd q (hq.imp_right (hinS q))
  have hWr' : ∀ q, scratch d (OnceInit.initStack Sc) q → scratchRet m Ss q := fun q hq ↦ hinS q (ret_of_scratch hq)
  rcases hJ.rep.2 with hC | ⟨c', M0, hO⟩
  swap
  · -- RUNNING: the claim waits
    refine OnceInit.once_wait (rt := rt.at γ.rt) ha hpc (by rw [hW]; exact hO.run) (fun q hq h ↦ ?_)
      (by rw [hW]; exact hJ.rep.held_of_running hO.run hidle hh) (by rw [hW]; exact hsh)
    rw [hW] at hq
    have h48 : (q - stackBelow d 48).toNat < 48 := h
    have h56 : (q - stackBelow d 48).toNat < 48 + 8 := Nat.lt_trans h48 (by decide)
    exact (hJ.stack_off (hin48 q h56)).1 (lockWord_job hq)
  -- a byte of the call's stack from `initialize`'s RSP up is off what `Once::call` writes
  have hhi : ∀ j < Absorb.fsz + 8, (rspOf d).toNat ≤ (frameBase m + BitVec.ofNat 64 j).toNat ∧
      scratchRet m Ss (frameBase m + BitVec.ofNat 64 j) := fun j hj ↦ by
    refine ⟨?_, scratchRet_frame hs.frame hj⟩
    rw [← hI.rsp, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases hC.word with hw | hw
  · -- INCOMPLETE: the call begins
    have hpre := initPre_now hJ hC hs hSc hI hcnt (lock_none hw)
    obtain ⟨S', σ', f, h1, h2, h3, h4, h5, h6⟩ := OnceInit.once_begin (rt := rt.at γ.rt) hpre ha hpc rfl hRd' hWr'
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hwr, fun q hq ↦ hquiet hw q (by rwa [hW1] at hq),
      S', σ', f, h1, h2, h3, h4, h5, fun m1 h7 h8 ↦ ?_⟩)))))
    obtain ⟨e1', -, e3, -, -, e6, e7⟩ := h6 m1 h7 h8
    have hf' : f = Kraken.label! claimOnceClosureLabel := congrArg Kraken.MachineState.pc e3
    subst hf'
    have hcb : OnceCallback rt (Sc + Once.closureFrame) γ.rt st₁.data m1 := e6
    obtain ⟨-, -, -, -, hk2, hs2, hrt1⟩ := id hcb
    have hbelow : ∀ q, onceFrameAt st₁.data q → q.toNat < (rspOf d).toNat ∧ scratchRet m Ss q := fun q hq ↦ by
      have h := OnceInit.once_frame hpre ha hq
      exact ⟨by omega, hinS q ((OnceInit.sr_iff hpre q).2 (by omega))⟩
    have hsM : SameOutside d.dmem m1.dmem fun q ↦ scratchRet m Ss q ∨ InRange (lockWord m0) 4 q := fun q hq ↦
      (hs2 q fun h ↦ h.elim (fun h ↦ hq (.inl (hbelow q h).2)) fun h ↦ hq (.inr (by rwa [hW1] at h))).trans
        (hso q fun h ↦ hq (.inl h))
    have hkM : Kept d.dmem m1.dmem := fun q h ↦ hk2 q (ha.kept q h)
    have hup : ∀ j < Absorb.fsz + 8, m1.dmem.get? (frameBase m + BitVec.ofNat 64 j) =
        d.dmem.get? (frameBase m + BitVec.ofNat 64 j) := fun j hj ↦ by
      obtain ⟨g1, g2⟩ := hhi j hj
      refine (hs2 _ fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_).trans (ha.same _ fun h ↦ ?_)
      · have := (hbelow _ h).1
        omega
      · rw [hW1] at h
        exact (hJ.stack_off g2).1 (lockWord_job h)
      · have hb := OnceInit.base_toNat hpre
        rw [NativeRustcX64.Sym.inRange_iff (by rw [hb]; omega), hb] at h
        omega
    obtain ⟨hJ3, hop⟩ := hJ.begin hw hsM hkM ⟨hrt1.2.1, hrt1.2.2.1, hrt1.2.2.2.2.1⟩ (by rw [← hW1]; exact h8)
    refine hG (some ⟨S', st₁.data, m1⟩) ⟨m1, _⟩ (.inr ⟨_, rfl, hJ3, hop, ?_, rfl, fun _ _ ↦ rfl⟩)
      (claimMove_same hsM (fun q hq _ ↦ hq.elim (hmq q) fun h ↦ by
        rw [ProverAsm.Runtime.eq_add_of_inRange h]
        exact hw.1 _ h) (Kept.toRel hkM))
    exact ⟨e1', hW1, d, γ.rt, hpre, hI, ha, hret, hcb, e7, hF.of_frame fun j _ hj ↦ hup j hj,
      (RetSlot.mk_of hI.rsp hI.ret).of_mem fun q hq ↦ by
        rw [ProverAsm.Runtime.eq_add_of_inRange hq]
        exact hup _ (Nat.lt_of_lt_of_le hq (by decide))⟩
  · -- COMPLETE: the call returns
    have hpre := initPre_now hJ hC hs hSc hI hcnt (lock_some hJ hC hs hw)
    have ho : OnceDone (frameAt m0 1344) s.1 :=
      (samePRep_once (J := readJ m0 lanes pin) readJ_header hC.rep.1).mp hw.2
    obtain ⟨S', σ', f, h1, h2, h3, h4, h5, h6⟩ :=
      OnceInit.once_done (rt := rt.at γ.rt) hpre ha hpc hret rfl hRd' hWr'
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hwr, S', σ', f, h1, h2, h3, h4, h5, fun s2 h7 ↦ ?_⟩)))))))
    have hP := h6 s2 h7
    have hw2 : WordAt s2.data.dmem (lockWord m0) 4 0 := by rw [← hW]; exact hP.word
    have hsM : SameOutside d.dmem s2.data.dmem (scratchRet m Ss) := fun q hq ↦ by
      by_cases hin : InRange (lockWord m0) 4 q
      · rw [hw2.byte4 (by decide) hin, hw.byte4 (by decide) hin]
      · exact (hP.same q fun h ↦ h.elim (fun h ↦ hin (by rwa [hW] at h)) fun h ↦ hq (hWr' q h)).trans (hso q hq)
    have hkM : Kept d.dmem s2.data.dmem := fun q h ↦ hP.kept q (ha.kept q h)
    have hup : ∀ j < Absorb.fsz + 8, s2.data.dmem.get? (frameBase m + BitVec.ofNat 64 j) =
        d.dmem.get? (frameBase m + BitVec.ofNat 64 j) := fun j hj ↦ by
      obtain ⟨g1, g2⟩ := hhi j hj
      refine (hP.same _ fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_).trans (ha.same _ fun h ↦ ?_)
      · rw [hW] at h
        exact (hJ.stack_off g2).1 (lockWord_job h)
      · have := (OnceInit.s0_iff hpre _).1 h
        omega
      · have hb := OnceInit.base_toNat hpre
        rw [NativeRustcX64.Sym.inRange_iff (by rw [hb]; omega), hb] at h
        omega
    refine hG none s2 (.inl ?_) ((claimMove_same hsM (fun q hq _ ↦ hmq q hq) (Kept.toRel hkM)).mono fun _ ↦ .inl)
    rw [opens_done ho]
    exact
      { job := hJ.stack hsM (Kept.toRel hkM)
        idle := hidle
        shut := rfl
        once := ho
        past :=
          { df := hP.df
            frame := (hF.of_regs hP.saved).of_frame fun j _ hj ↦ hup j hj
            place := .inr ⟨hP.pc, hP.rsp.trans (by rw [stackBelow, hI.rsp]),
              (RetSlot.mk_of hI.rsp hI.ret).of_mem fun q hq ↦ by
                rw [ProverAsm.Runtime.eq_add_of_inRange hq]
                exact hup _ (Nat.lt_of_lt_of_le hq (by decide))⟩ } }

/-! ## `stable` -/

/-- **The field `stable` at boundary `3`.** While this claim is the opener, the other claim's step can be any that
leaves the model's flag of this claim. -/
theorem RunAt3.stable {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (h3 : RunAt3 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 lanes pin cx a)
    (h : OtherMove rt Ss σ0 T sc lanes m0 msg pin cx a w c i m st.data.dmem γ s M' γ' s') :
    RunAt3 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  rcases h3 with h3 | ⟨o, hon, hJ, hop, hoc, hst, hstk⟩
  · exact .inl (h3.stable hs h)
  have hloc := otherSteps_loc h.step
  refine .inr ⟨o, hon, hJ.other hs h, ?_, hoc, ?_, fun q hq ↦ (h.same q (.inl hq)).trans (hstk q hq)⟩
  · unfold Opens
    rw [hloc]
    exact hop
  · have h1 : st.data = { o.m1 with dmem := st.data.dmem } := congrArg Kraken.MachineState.data hst
    have h2 := congrArg Kraken.MachineState.pc hst
    rw [h2]
    exact (congrArg (fun x : MachineData ↦
      (⟨{ x with dmem := M' }, Kraken.label! claimOnceClosureLabel⟩ : MachineState)) h1 :)

/-- At the boundaries `0` to `2` the call has no `Once::call` open, in the machine and in the model. -/
theorem RunAt0.link {on : Option OnceRun} {st : MachineState}
    (h : RunAt0 rt Ss σ0 T sc lanes m0 msg pin cx a w c i m γ on st s) : OnLink m0 s c on := by
  rw [h.shut]
  exact .idle h.idle

theorem RunAt1.link {ka : Nat} {on : Option OnceRun} {st : MachineState}
    (h : RunAt1 rt Ss σ0 T sc lanes m0 msg pin cx a ka w c i m γ on st s) : OnLink m0 s c on := by
  rw [h.shut]
  exact .idle h.idle

theorem RunAt2.link {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (h : RunAt2 rt Ss σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s) : OnLink m0 s c on := by
  rcases h with h | ⟨-, hidle, hon, -⟩
  · rw [h.shut]
    exact .idle h.idle
  · rw [hon]
    exact .idle hidle

/-- **The machine's record of the open call is the model's** at boundary `3`. -/
theorem RunAt3.link {ka ki : Nat} {on : Option OnceRun} {st : MachineState}
    (h3 : RunAt3 rt Ss Sc σ0 T sc lanes m0 msg pin cx a ka ki w c i m γ on st s) : OnLink m0 s c on := by
  rcases h3 with h3 | ⟨o, hon, -, hop, hoc, -⟩
  · rw [h3.shut]
    exact .idle h3.idle
  · rw [hon]
    exact .opener hop hoc.word

end

end

#guard_axioms RunJob.begin
#guard_axioms run_seg2
#guard_axioms RunAt3.stable
#guard_axioms RunAt3.link

end ProverAsm.Commit.X64.Keep
