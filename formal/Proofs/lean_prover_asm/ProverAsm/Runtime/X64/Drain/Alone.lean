module

public import ProverAsm.Runtime.X64.Drain.Steps
public import ProverAsm.Runtime.X64.LoneMachine
public import ProverAsm.Runtime.LibcWitness.Dispatch
import ProverAsm.Heavy

/-!
# A dispatch in which only the dispatcher takes claims, on the pinned `parallel::drain`

`drain_alone`: the cut of the pool's contract with `j = 0`. There are two threads or more (`PoolThere.two`), and no
worker joins the dispatch. The site opens the dispatch, wakes the workers and calls `drain`. The pinned code of `drain`
takes every range of the tasks on the dispatcher's thread, calls the job's trampoline on each, and returns. The site
waits, with no worker to wait for. The premises are the entry premises of `DrainSpecMachine`: the pool in its place, a
site that does what `QuietOpen` and `QuietWait` say, and a job that is safe on the pool's machine (`Safe`) for each
legal place of the claims' stacks.

The end holds after each later step of the workers (`Late`): a worker that starts late, sleeps or wakes up after the end
of the wait.

**What this is not.** It is not the pool's contract (`DrainSpec`), and it does not replace that premise. The program's
steps are those of one thread. It says nothing of a worker that joins (`j ≥ 1`), of a worker that starts or wakes
during the dispatch, of the workers' own code, or of the order in which two threads see each other's writes. All of this
stays in the trusted contract (`TCB-runtime.md`, "The pool's dispatch").

It takes no contract of `drain`. It asks the C library's contracts (`LoneLib`, `FutexWakeSpec`), the pinned `Once::call`
at its place, `OwnFixed` (`Runtime/X64/LoneMachine.lean`), and that `TOPOLOGY` does not wrap around the address space.
-/

namespace ProverAsm.Runtime.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverX64V3Clmul.Isa
open ProverAsm.Runtime.LibcWitness (Kp entry_local Opens Prk prk_start site_off started_congr slot_scratchRet Fr
  DrainPre.congr)

public section

/-- The bytes of `drain`'s frame that it reads after a claim: its locals and the saved registers. -/
@[expose] def Fme (m : MachineData) (q : BitVec 64) : Prop := InRange (rspOf m - 72#64) 72 q

section
variable {m : MachineData} {S : Nat} {q : BitVec 64}

/-- `drain`'s 88 bytes are on the stack that its contract gives. -/
theorem in_ret (hs : StackOk m (S + drainFrame)) (h : InRange (rspOf m - 80#64) 88 q) :
    scratchRet m (S + drainFrame) q := by
  have h1 := hs.1
  have h2 := hs.2.1
  unfold drainFrame at h1
  have e : (rspOf m - 80#64).toNat = (rspOf m).toNat - 80 := toNat_sub_of_le _ _ (by show 80 ≤ _; omega)
  have e' : (rspOf m - BitVec.ofNat 64 (S + 128)).toNat = (rspOf m).toNat - (S + 128) := by
    rw [toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  rw [inRange_iff (by omega)] at h
  unfold scratchRet drainFrame
  rw [inRange_iff (by omega)]
  omega

/-- The bytes below the return address are `drain`'s scratch stack. -/
theorem in_scratch (hs : StackOk m (S + drainFrame)) (h : InRange (rspOf m - 80#64) 80 q) :
    scratch m (S + drainFrame) q := by
  have h1 := hs.1
  have h2 := hs.2.1
  unfold drainFrame at h1
  have e : (rspOf m - 80#64).toNat = (rspOf m).toNat - 80 := toNat_sub_of_le _ _ (by show 80 ≤ _; omega)
  have e' : (rspOf m - BitVec.ofNat 64 (S + 128)).toNat = (rspOf m).toNat - (S + 128) := by
    rw [toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  rw [inRange_iff (by omega)] at h
  unfold scratch drainFrame
  rw [inRange_iff (by omega)]
  omega

/-- The frame is in the 80 bytes, above the return address of a call. -/
theorem Fme.in80 (hs : StackOk m (S + drainFrame)) (h : Fme m q) : InRange (rspOf m - 80#64) 80 q := by
  have h1 := hs.1
  unfold drainFrame at h1
  unfold Fme InRange at *
  bv_omega

/-- **The stack below `drain`'s frame is a legal place for every claim** (`Placed`), and is `drain`'s scratch stack. -/
theorem placed_below {T : Nat} {σ : RtState} (hs : StackOk m (S + drainFrame)) (ha : (rspOf m).toNat % 16 = 8) :
    Placed S T (fun _ ↦ rspOf m - 80#64) σ m m.dmem ∧
      ∀ q, InRange (rspOf m - 80#64 - BitVec.ofNat 64 S) (S + 8) q → scratch m (S + drainFrame) q := by
  have h1 : ∀ q, InRange (rspOf m - 80#64 - BitVec.ofNat 64 S) (S + 8) q → scratch m (S + drainFrame) q := by
    intro q hq
    have hs1 := hs.1
    have := hs.2.1
    unfold scratch
    unfold InRange drainFrame at *
    have := (rspOf m).isLt
    bv_omega
  have h2 := hs.1
  have h3 := hs.2.1
  unfold drainFrame at h2
  refine ⟨⟨fun w _ ↦ ⟨?_, ?_, ?_⟩, fun w _ q hq ↦ ⟨mapped_of_scratchRet hs (ret_of_scratch (h1 q hq)), .inl (h1 q hq)⟩,
    fun _ _ ↦ rfl⟩, h1⟩ <;> bv_omega

end

section
variable [Host] {k kO : Nat} {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
  {fp : X → Conf → Nat → Foot} {x : MachineData}

/-- **What the run of the claims needs of the dispatch `D`**, with `drain` entered at `x`. -/
structure Env0 (D : Disp) (x : MachineData) : Prop where
  rsp : rspOf x = rspOf D.m
  rdi : reg x .rdi = reg D.m .rdi
  stk : D.stk 0 = rspOf D.m - 80#64
  ok : StackOk D.m (D.S + drainFrame)
  al : (rspOf D.m).toNat % 16 = 8
  cell : WordAt D.mem D.cell 8 0
  id0 : D.idAt 0 = D.cell
  idoff : ∀ q, InRange D.cell 8 q → ¬ scratchRet D.m (D.S + drainFrame) q
  kp : ∀ q, Kp D q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q
  geo : Geo x

/-- **`drain`'s return**, all tasks done: the job's end holds of the memory for a ghost state, whose runtime is in
place; and the bytes `Kp` are as at the entry. -/
structure Done (D : Disp) (Post : Ghost → DataMem → Prop) (x : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf x
  rsp : rspOf st.data = rspOf x + 8#64
  saved : ∀ g, calleeSaved g = true → st.data.regs.get64 g = x.regs.get64 g
  df : st.data.df = false
  fin : ∃ γ, Post γ st.data.dmem ∧ RtAt D.rt γ.rt st.data.dmem ∧ ∀ q, Counts (reg D.m .rdi) q → ¬ γ.rt.own q
  keep : ∀ q, Kp D q → st.data.dmem.get? q = D.mem.get? q
  map : ∀ q, scratch D.m (D.S + drainFrame) q → (st.data.dmem.get? q).isSome

omit [Host] in
/-- At rest, `drain`'s 88 bytes and the `Pool` are data memory. -/
theorem frm_of_rests (E : Env0 D x) {γ : Ghost} {d : DataMem} (h : Rests D (Fme D.m) γ d) : Frm x d := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hq : InRange (rspOf D.m - 80#64) 88 (rspOf x - 80#64 + BitVec.ofNat 64 i) := by
      rw [E.rsp]; exact LibcWitness.inRange_ofNat hi (by decide)
    by_cases h8 : InRange (rspOf D.m - 80#64) 80 (rspOf x - 80#64 + BitVec.ofNat 64 i)
    · exact (h _ (.inl (.inl (.inr (in_scratch E.ok h8))))).1
    · refine (h _ (.inr (.inl (.inr (.inl ?_))))).1
      unfold InRange at *
      bv_omega
  · exact (h _ (.inr (.inr (.inl (by rw [E.rdi]; exact LibcWitness.inRange_ofNat hi (by decide)))))).1

omit [Host] in
/-- `drain`'s own writes are bytes that each worker has for itself, and none of `Kp`. -/
theorem own_local (E : Env0 D x) {q : BitVec 64} (h : Own x q) : D.Local q ∧ ¬ Kp D q := by
  rcases h with h | h
  · rw [E.rsp] at h
    have h' := in_scratch E.ok (Nat.lt_of_lt_of_le h (by decide))
    exact ⟨.inl (.inr h'), fun hk ↦ (E.kp q hk).1 h'⟩
  · rw [E.rdi] at h
    exact ⟨.inr (.inr (.inl h)), fun hk ↦ (E.kp q hk).2 h⟩

/-- **The claims of the dispatcher**, from the call of the trampoline on the tasks from `v` to `w`: each claim runs to
its return, and `drain`'s loop takes the next range, to `drain`'s own return; or a claim stops. -/
theorem loop_run (hd : NativeRustcX64.Placed ParallelDrain.code k) (ho : NativeRustcX64.Placed OnceCall.code kO)
    (L : LoneLib D.rt (D.tbs 0)) (hown : OwnFixed D.rt) (hs : Safe D Post Inv fp) (E : Env0 D x)
    (hT : 0 < D.T) (hx : Mapped x.dmem (rspOf x) 8) :
    ∀ (j v w r : Nat) (st : MachineState) (y : X) (C : Conf) (d : DataMem), D.job.tasks - v ≤ j →
      Calls k x D.job D.T v w r st → (r = 57 ∨ r = 93 ∧ reg st.data .rbp = 1) → Idle D (Fme D.m) Inv y C d →
      C.next = v → SameOutside d st.data.dmem D.Local → Kept d st.data.dmem →
      (∀ q, Kp D q → st.data.dmem.get? q = D.mem.get? q) →
      Eventually (step1 Host.exe) (fun st' ↦ Done D Post x st' ∨ D.stop st') st := by
  have h1 := E.ok.1
  have h2 := E.ok.2.1
  unfold drainFrame at h1
  have e80 : (rspOf D.m - 80#64).toNat = (rspOf D.m).toNat - 80 := toNat_sub_of_le _ _ (by show 80 ≤ _; omega)
  have hF : ∀ q, Fme D.m q → D.Local q ∧ ¬ D.Stk 0 q ∧ ¬ InRange (D.idAt 0) 8 q := fun q hq ↦ by
    have h80 := hq.in80 E.ok
    refine ⟨.inl (.inr (in_scratch E.ok h80)), fun h ↦ ?_, fun h ↦ ?_⟩
    · unfold Disp.Stk at h
      rw [E.stk] at h
      unfold Fme at hq
      unfold InRange at *
      bv_omega
    · rw [E.id0] at h
      exact E.idoff q h (ret_of_scratch (in_scratch E.ok h80))
  intro j
  induction j with
  | zero =>
    intro v w r st y C d hj hc
    have := hc.lt
    have := hc.le
    omega
  | succ j ih =>
    intro v w r st y C d hj hc hr hI hn hso hk hkp
    obtain ⟨m0, pc⟩ := st
    have hpc := hc.pc
    dsimp only at hpc hso hk hkp hr
    subst hpc
    have hrs : rspOf m0 = rspOf D.m - 80#64 := by rw [← E.rsp]; exact hc.rsp
    have hcell : WordAt m0.dmem D.cell 8 0 := E.cell.of_agree fun i hi ↦
      hkp _ (.inl (.inl (LibcWitness.inRange_ofNat hi (by decide))))
    have hstk : StackOk m0 D.S := by
      refine ⟨by rw [hrs, e80]; omega, by rw [hrs, e80]; omega, fun i hi ↦ hk _ (hI.loc _ (.inl ?_)).1⟩
      refine .inl (.inl ⟨0, hT, ?_⟩)
      unfold Disp.Stk
      rw [E.stk, hrs]
      exact LibcWitness.inRange_ofNat hi (by omega)
    have hcp : ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨C.next, w, 0⟩ m0 :=
      ⟨hc.rdi, hc.rsi.trans hn.symm, hc.rdx, hstk, by have := E.al; rw [hrs, e80]; omega, fun _ _ h ↦ h, hcell, trivial,
        trivial, hc.df⟩
    refine (ProverAsm.Runtime.next_run L hown ho hT hs hF hI (by rw [hn]; exact hc.lt) hc.le hcp (hrs.trans E.stk.symm)
      (fun _ ↦ by rw [E.id0]; exact hcell) hso hk).bind fun st1 h ↦ ?_
    rcases h with b | h
    swap
    · exact .done _ (.inr h)
    obtain ⟨y', C', hI', hn'⟩ := b.idle
    have sv : ∀ g, calleeSaved g = true → reg st1.data g = reg m0 g := b.saved
    have hA : At x D.job D.T w st1.data := by
      refine ⟨by rw [b.rsp, hc.rsp]; bv_omega, (sv .rbx rfl).trans hc.rbx, by rw [sv .r12 rfl]; exact hc.r12,
        (sv .r14 rfl).trans hc.r14, by rw [sv .r15 rfl]; exact hc.r15, b.df, ?_, ?_⟩
      · refine hc.ctr.of_agree fun i hi ↦ b.keep _ (.inr (.inl ?_))
        rw [E.rdi]
        unfold InRange poolCounter poolBytes
        bv_omega
      · refine hc.saves.of_agree fun i hi1 hi2 ↦ b.keep _ ?_
        rw [E.rsp]
        by_cases h80 : i < 80
        · refine .inr (.inr ?_)
          unfold Fme InRange
          bv_omega
        · refine .inl (.inr (.inl ?_))
          unfold InRange
          bv_omega
    have hkp1 : ∀ q, Kp D q → st1.data.dmem.get? q = D.mem.get? q := fun q hq ↦
      (b.keep q (.inl hq)).trans (hkp q hq)
    have hpc1 : st1.pc = Host.addrOf (k + 57) ∨ st1.pc = Host.addrOf (k + 93) ∧ reg st1.data .rbp = 1 := by
      rcases hr with rfl | ⟨rfl, hr⟩
      · exact .inl (b.pc.trans hc.ret)
      · exact .inr ⟨b.pc.trans hc.ret, (sv .rbp rfl).trans hr⟩
    have hfr := frm_of_rests E hI'.loc
    refine (back_run hd E.geo (by omega) hfr hA hpc1).bind fun st2 ⟨e, h⟩ ↦ ?_
    rcases h with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3, p4, p5⟩
    · refine (leave_run hd E.geo hx (by rw [e]; exact hfr) p3 p1).mono fun st3 ⟨q1, q2, q3, q4, q5⟩ ↦
        .inl ⟨q1, q2, q3, q4, ?_, by rw [q5, e]; exact hkp1, fun q hq ↦ by
          rw [q5, e]; exact (hI'.loc q (.inl (.inl (.inr hq)))).1⟩
      rw [q5, e]
      obtain ⟨γ, g1, g2, g3⟩ := hI'.post hs (by rw [hn']; exact p2) fun q hq ↦ hkp1 q (.inl hq)
      exact ⟨γ, g1, g2, fun q hq ↦ (g3 q (.inr (.inl (.inr (.inr (.inr hq)))))).2.1⟩
    · refine (next_run hd E.geo (by rw [e]; exact hfr) p2 p5 p1 (p3.trans ((sv .r13 rfl).trans hc.r13)) p4).bind
        fun st3 ⟨w', hc', hb', hw'⟩ ↦ ?_
      rw [e] at hw'
      refine ih w w' 93 st3 y' C' st1.data.dmem (by have := hc.lt; have := hc.le; omega) hc' (.inr ⟨rfl, hb'⟩) hI' hn'
        (hw'.1.mono fun q hq ↦ (own_local E hq).1) hw'.2 fun q hq ↦ ?_
      rw [hw'.1 q fun h ↦ (own_local E h).2 hq]
      exact hkp1 q hq

/-- **`drain` on the dispatcher's thread alone**, from its entry `x`: it takes all the tasks and returns, or a claim
stops. -/
theorem entry_run (hd : NativeRustcX64.Placed ParallelDrain.code k) (ho : NativeRustcX64.Placed OnceCall.code kO)
    (L : LoneLib D.rt (D.tbs 0)) (hown : OwnFixed D.rt) (hs : Safe D Post Inv fp) (E : Env0 D x)
    (hpre : DrainPre D.S D.T D.job D.cell D.first 0 x) (hT4 : 4 * D.T < 2 ^ 64)
    (htn : NoWrap (addrOf topologyLabel) topoBytes)
    (ha : Apart (rspOf x - 80#64) 88 (addrOf topologyLabel) topoBytes)
    (hb : Apart (reg x .rdi) poolBytes (addrOf topologyLabel) topoBytes)
    (hv1 : Apart (rspOf x - 80#64) 88 (D.job.vtable + BitVec.ofNat 64 vtableCall) 8)
    (hv2 : Apart (reg x .rdi) poolBytes (D.job.vtable + BitVec.ofNat 64 vtableCall) 8)
    (hl : Rests D (Fme D.m) ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem)
    (hso : SameOutside D.mem x.dmem D.Local) (hk : Kept D.mem x.dmem)
    (hkp : ∀ q, Kp D q → x.dmem.get? q = D.mem.get? q)
    (hrt : ∀ d, SameOutside D.mem d D.Local → Kept D.mem d → RtAt D.rt D.σ d) :
    Eventually (step1 Host.exe) (fun st ↦ Done D Post x st ∨ D.stop st) ⟨x, Kraken.label! drainLabel⟩ := by
  obtain ⟨y, C, hI, hn⟩ := idle_init (F := Fme D.m) hs hl
  have hT : 0 < D.T := Nat.lt_of_le_of_lt (Nat.zero_le _) hpre.2.2.2.2.2.2.2.1
  have hfm : ∀ d, Kept D.mem d → Frm x d := fun d h ↦ by
    have hf := frm_of_rests E (d := D.mem) hl
    exact ⟨fun i hi ↦ h _ (hf.1 i hi), fun i hi ↦ h _ (hf.2 i hi)⟩
  have hf := hfm _ hk
  have hx : Mapped x.dmem (rspOf x) 8 := fun i hi ↦ by
    have := hf.1 (80 + i) (by omega)
    rwa [← addr_add, show BitVec.ofNat 64 80 = 80#64 from rfl, BitVec.sub_add_cancel] at this
  refine (head_run hd E.geo hf hpre hT4 htn ha hb).bind fun u ⟨m1, m2, h⟩ ↦ ?_
  have scr : ∀ q, InRange (rspOf x - 80#64) 80 q → scratch D.m (D.S + drainFrame) q := fun q hq ↦
    in_scratch E.ok (by rwa [E.rsp] at hq)
  have hso1 : SameOutside D.mem u.data.dmem D.Local := fun q hq ↦
    (m1 q fun h ↦ hq (.inl (.inr (scr q h)))).trans (hso q hq)
  have hk1 : Kept D.mem u.data.dmem := fun q hq ↦ m2 q (hk q hq)
  have hkp1 : ∀ q, Kp D q → u.data.dmem.get? q = D.mem.get? q := fun q hq ↦
    (m1 q fun h ↦ (E.kp q hq).1 (scr q h)).trans (hkp q hq)
  rcases h with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3, p4⟩
  · refine (leave_run hd E.geo hx (hfm _ hk1) p3 p1).mono fun st ⟨q1, q2, q3, q4, q5⟩ ↦
      .inl ⟨q1, q2, q3, q4, ?_, by rw [q5]; exact hkp1, fun q hq ↦ by
        rw [q5]; exact hk1 q (hl q (.inl (.inl (.inr hq)))).1⟩
    rw [q5]
    obtain ⟨γ, g1, g2⟩ := LibcWitness.machine_none hs p2 (M := u.data.dmem)
      (fun q ↦ ⟨fun h ↦ hso1 q h, fun h ↦ hk1 q (hl q (.inl h)).1⟩) fun q hq ↦ hkp1 q (.inl hq)
    exact ⟨γ, g2, by rw [g1]; exact hrt _ hso1 hk1, fun q hq ↦ by
      rw [g1]; exact (hl q (.inr (.inl (.inr (.inr (.inr hq)))))).2.1⟩
  · have hsl : VtableSlotAt u.data.dmem D.job.vtable vtableCall D.job.entry := by
      obtain ⟨-, -, -, -, -, ⟨-, -, -, -, h5, h6⟩, -⟩ := hpre
      refine ⟨h5.of_agree fun i hi ↦ m1 _ fun h ↦ ?_, h6⟩
      have g := E.geo.nw
      have b := E.geo.base
      unfold NoWrap vtableCall at *
      unfold Apart at hv1
      have hi' : (D.job.vtable + BitVec.ofNat 64 40 + BitVec.ofNat 64 i).toNat =
          (D.job.vtable + BitVec.ofNat 64 40).toNat + i := by bv_omega
      rw [inRange_iff (by omega)] at h
      omega
    refine (first_run hd E.geo (hfm _ hk1) p2 p4 p1 p3 hsl hv1 hv2).bind fun st ⟨w, hc, hw⟩ ↦ ?_
    refine loop_run hd ho L hown hs E hT hx _ _ w 57 st y C D.mem (Nat.le_refl _) hc (.inl rfl) hI hn
      (fun q hq ↦ ?_) (fun q hq ↦ hw.2 q (hk1 q hq)) fun q hq ↦ ?_
    · rw [hw.1 q fun h ↦ hq (own_local E h).1]
      exact hso1 q hq
    · rw [hw.1 q fun h ↦ (own_local E h).2 hq]
      exact hkp1 q hq

/-! ## The dispatch -/

/-- **A dispatch in which no worker joins** (`j = 0`), on the pinned `parallel::drain`: from the instruction that opens
the dispatch, the program reaches a stop that the claims may reach, or the end of the site's wait at `out`. There no
worker has joined (`Waited p 0`), and for some ghost state `γ`, whose runtime is in place, the job's end holds of the
memory after EVERY later step of the pool's threads (`Late`): a worker that starts late, goes to sleep (parks), or is
woken, with its writes to `LateFree`, to the runtime's memory and to unmapped memory.

The premises on the dispatch are those of `DrainSpecMachine`, without the four that the proof does not need:
`TlsScratch`, `CellsGot`, `CounterRoom` (the pinned loop asks for no more tasks than are left, so with one taker the
counter ends at the task count) and `StopsOk`. The premises that the pool's contract does not have are the two places
of the code (`hd`, `ho`), the C library's contracts at the budget `rt.budget` (`L`, `hwake`), `OwnFixed rt`, and that
`TOPOLOGY` does not wrap around (`htn`).

**This theorem must not discharge `DrainSpecMachine` in an end theorem.** `step1` is the run of one thread. In Lean
its conclusion gives that of the premise, but a real dispatch has `T ≥ 2` threads, and any `j` of them can join. With
the
premise discharged, the end theorem would no longer show that the concurrent part is trusted: `j ≥ 1`, late steps DURING
the dispatch, the workers' code, and the memory model. -/
theorem drain_alone (hd : NativeRustcX64.Placed ParallelDrain.code k) (ho : NativeRustcX64.Placed OnceCall.code kO)
    {rt : Runtime} {tb : BitVec 64} (L : LoneLib rt tb) (hwake : FutexWakeSpec rt.budget) (hown : OwnFixed rt)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) {S T c off : Nat} {job : Job} {cell wp : BitVec 64} {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {Post : Ghost → DataMem → Prop}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop} {μ : MachineState → Nat}
    {o : MachineState} {m : MachineData} (htb : tbs 0 = tb) (hpre : DrainPre S T job cell c 0 m)
    (hce : cell = tbs 0 + addrOf workerIdDtpoffLabel) (hrt : RtAt rt σ m.dmem)
    (hoff : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p)
    (P : PoolThere S T tbs off cell σ lines job wp m)
    (hen : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0)
    (hex : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0)
    (hqo : QuietOpen Host.exe rt S T wp σ slot priv o m J μ) (hq : QuietWait Host.exe (reg m .rdi) slot m J out I)
    (hsafe : ∀ stk mem, Placed S T stk σ m mem →
      let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem,
        fun w ↦ tbs w + addrOf workerIdDtpoffLabel, WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩
      D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
        Safe D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
          ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') Inv fp) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨
      st.pc = out ∧ I st ∧ Waited (reg m .rdi) 0 st.data.dmem ∧ ∃ γ : Ghost, RtAt rt γ.rt st.data.dmem ∧
        ∀ σ' d', Late rt T wp tbs γ.rt st.data.dmem σ' d' → Post { γ with rt := σ' } d') o := by
  subst htb
  obtain rfl : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp := by
    rw [P.array.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  generalize hwp : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp at *
  obtain ⟨hstk, halign, -, hnwP, hc, hjob, hcell, -, -⟩ := id hpre
  have hT : 0 < T := by have := P.two; omega
  have hstk1 := hstk.1
  have hstk2 := hstk.2.1
  obtain ⟨hpl, hown'⟩ := placed_below (T := T) (σ := σ) hstk halign
  obtain ⟨hsl, X, Inv, fp, hs⟩ := hsafe _ _ hpl
  have hcm : ∀ q, Counts (reg m .rdi) q → (m.dmem.get? q).isSome := fun q h ↦
    h.elim hen.1.isSome_of_inRange hex.1.isSome_of_inRange
  have hDwp : Disp.wp ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 80#64, m.dmem,
      fun w ↦ tbs w + addrOf workerIdDtpoffLabel, WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩ = wp := hwp
  obtain ⟨hloc, hkps⟩ := entry_local
    (D := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, _, _, _, _, slot, priv, stop⟩) hT hstk
    (by rw [hDwp]; exact P) (fun _ ↦ hown') hc hcell hoff (fun _ ↦ rfl) hsl hcm
  have hpv : ∀ q, priv q → ¬ InRange (reg m .rdi) poolBytes q ∧ ¬ InRange wp (workerBytes * T) q := fun q h ↦ by
    have hb := (hsl q (.inr h)).2.2.2.1
    exact ⟨fun h' ↦ hb (.inl h'), fun h' ↦ hb (.inr (.inl (by rw [hDwp]; exact ⟨P.two, .inr (.inl h')⟩)))⟩
  -- The site's run to the call of `drain`, at `x`.
  refine (LibcWitness.open_from (fun S' h ↦ hwake.up h) hstk hrt P hpv hqo).bind fun st0 hop ↦ ?_
  have hdf0 := (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).1
  have hret0 : ∀ q, InRange (rspOf m) 8 q → st0.data.dmem.get? q = m.dmem.get? q := fun q h ↦
    (hqo.last st0 hop.j hop.pc hop.rsp hop.rdi).2 q (.inr (.inl h))
  have hE : ∀ q, ¬ scratch m (S + drainFrame) q → ¬ StartMem σ T tbs q → st0.data.dmem.get? q = m.dmem.get? q :=
    fun q h1 h2 ↦ hop.eq hqo hen hstk h1 fun h ↦ h2 (prk_start P hqo.woken h)
  have hK0 : Kept m.dmem st0.data.dmem := fun q h ↦ hop.kept q (hqo.mapped q h)
  have hJ0 := hop.j
  have hpc0 := hop.pc
  have hr0 : rspOf st0.data = rspOf m := hop.rsp
  have hdi0 : reg st0.data .rdi = reg m .rdi := hop.rdi
  let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, fun _ ↦ rspOf m - 80#64, m.dmem,
    fun w ↦ tbs w + addrOf workerIdDtpoffLabel, WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩
  have hLoc : ∀ q, ¬ D.Local q → st0.data.dmem.get? q = m.dmem.get? q := fun q hn ↦
    hop.eq hqo hen hstk (fun h ↦ hn (.inl (.inr h))) fun ⟨i, h0, hi, hw, h⟩ ↦ hn (.inr (.inr (.inr ⟨i, h0, hi, by
      obtain ⟨harr, -⟩ := site_off hrt P hpv hqo.woken
      obtain ⟨e1, e2⟩ := started_congr (d := o.data.dmem) (d' := m.dmem)
        (Nat.le_of_lt (Nat.lt_of_lt_of_le (hrt.2.1.2.2 _ P.live.2.1).2.2.2.1 (by decide)))
        (fun q hq ↦ hqo.same q (fun h ↦ (harr q hq).1 (.inl h)) (fun h ↦ (harr q hq).1 (.inr (.inl h)))
          (fun h ↦ (harr q hq).1 (.inr (.inr (.inl h)))) (harr q hq).2
          fun i h0 hi hw h ↦ (harr q hq).1 (.inr (.inr (.inr ⟨i, h0, hi, hw, h⟩)))) hi
      show WordAt m.dmem (onceAddr D.wp i) 4 0 ∧ InRange (parkerOf m.dmem D.wp i) 4 q
      rw [show D.wp = wp from hDwp, e2]
      exact ⟨e1 hw, h⟩⟩)))
  obtain ⟨x, pc⟩ := st0
  dsimp only at hdf0 hret0 hE hK0 hpc0 hr0 hdi0 hLoc
  subst hpc0
  have hprex : DrainPre S T job cell c 0 x := DrainPre.congr hpre hr0 hdi0 hdf0 hK0 fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact hE q (fun h ↦ (P.far q (.inl ⟨P.two, .inl hq⟩)).2 (ret_of_scratch h)) fun h ↦ (P.late P.two q (.inl h)).1 hq
    · exact hE q (fun h ↦ (P.far q (.inr (.inl hq))).2 (ret_of_scratch h)) fun h ↦ (P.late P.two q (.inl h)).2.2.1 hq
    · obtain ⟨-, -, v1, -, v2⟩ := P.vtable q hq
      exact hE q (fun h ↦ v1 (ret_of_scratch h)) fun h ↦ v2 (.inl h)
  have hretx : retOf x = retOf m := LibcWitness.retOf_congr hr0 hret0
  have hKpx : ∀ q, Kp D q → x.dmem.get? q = m.dmem.get? q := fun q hq ↦ hE q (hkps q hq).1 (hkps q hq).2
  -- `drain`'s 88 bytes are apart from what its code reads elsewhere.
  have e80 : (rspOf m - 80#64).toNat = (rspOf m).toNat - 80 :=
    toNat_sub_of_le _ _ (by unfold drainFrame at hstk1; show 80 ≤ _; omega)
  have hpool : ∀ q, InRange (reg m .rdi) poolBytes q → ¬ scratchRet m (S + drainFrame) q := fun q h ↦
    (P.far q (.inl ⟨P.two, .inl h⟩)).2
  have ap : ∀ (b : BitVec 64) (n : Nat), 0 < n → (∀ i < n, ¬ scratchRet m (S + drainFrame) (b + BitVec.ofNat 64 i)) →
      Apart (rspOf m - 80#64) 88 b n := fun b n hn h ↦
    OnceWalk.apart_of_no_byte (by decide) hn (by unfold drainFrame at hstk1; omega) fun i hi hin ↦
      h i hi (in_ret hstk hin)
  have hvt : ∀ i < 8, InRange (job.vtable + BitVec.ofNat 64 vtableCall) 8
      (job.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := fun i hi ↦
    LibcWitness.inRange_ofNat hi (by decide)
  have htp : ∀ i < topoBytes, DispatchStatics cell (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (LibcWitness.inRange_ofNat hi (by decide))
  have E : Env0 D x :=
    { rsp := hr0
      rdi := hdi0
      stk := rfl
      ok := hstk
      al := halign
      cell := hcell
      id0 := hce.symm
      idoff := fun q hq ↦ (P.far q (.inr (.inl (.inr (.inr hq))))).2
      kp := fun q hq ↦ ⟨(hkps q hq).1, fun hq' ↦ ?_⟩
      geo := ⟨by rw [hr0]; unfold drainFrame at hstk1; omega, by rw [hr0]; exact hstk2, by rw [hdi0]; exact hnwP, by
        rw [hr0, hdi0]
        exact ap _ _ (by decide) fun i hi ↦ hpool _ (LibcWitness.inRange_ofNat hi (by decide))⟩ }
  swap
  · have hin : InRange (reg m .rdi) poolBytes q := by
      have hq' : InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q := hq'
      unfold InRange poolCounter poolBytes at *
      bv_omega
    rcases hq with (h | ⟨-, w, hw, h⟩) | h | h | h
    · exact (P.apart q ⟨P.two, .inl hin⟩).1 (.inr (.inr h))
    · exact (P.ids w hw q h).2.2.2.1 hq'
    · obtain ⟨i, hi, rfl⟩ := InRange.offset h
      exact hpool _ hin (slot_scratchRet hstk hi)
    · exact (hsl q (.inl h)).2.2.2.1 (.inl hin)
    · have hq' : InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q := hq'
      have h : Counts (reg m .rdi) q := h
      unfold Counts at h
      unfold InRange poolCounter poolEntry poolExited at *
      bv_omega
  have hgot : ∀ q, D.Local q → GotApart q 1 := by
    rintro q ((⟨w, -, h⟩ | h) | (h | ⟨-, w, hw, h⟩) | h | ⟨i, h0, hi, hw, h⟩)
    · exact (hoff q (ret_of_scratch (hown' q h))).2.1
    · exact (hoff q (ret_of_scratch h)).2.1
    · exact (P.far q (.inr (.inl (.inr (.inr h))))).1.2.1
    · exact (P.ids w hw q h).1.2.1
    · refine (P.far q (.inl ⟨P.two, .inl ?_⟩)).1.2.1
      have h : InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q := h
      unfold InRange poolCounter poolBytes at *
      bv_omega
    · rw [show D.wp = wp from hDwp] at hw h
      have hw : WordAt m.dmem (onceAddr wp i) 4 0 := hw
      have h : InRange (parkerOf m.dmem wp i) 4 q := h
      exact (P.far q (.inr (.inr (.inr (.inl (.inl (.inl ⟨i, h0, hi, .inl
        ((P.live.2.2.2 i h0 hi).2.2.1 hw ▸ prk_rec h)⟩))))))).1.2.1
  have hrt' : ∀ d, SameOutside m.dmem d D.Local → Kept m.dmem d → RtAt rt σ d := fun d h1 h2 ↦
    rtAt_congr hrt (fun q hq ↦ h1 q fun h ↦ (hloc q (.inl h)).2.1 hq) (fun b hb q hq ↦ h2 q (live_mapped hrt hb hq))
      fun l hl i hi ↦ h1 _ fun h ↦ hgot _ h l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  have hrest : Rests D (Fme m) ⟨σ, fun w ↦ lineTok (lines w), fun _ ↦ False⟩ m.dmem := by
    rintro q (h | h | h | h)
    · exact hloc q (.inl h)
    · exact hloc q (.inr h)
    · have h : InRange (reg m .rdi) poolBytes q := h
      have hf := (P.far q (.inl ⟨P.two, .inl h⟩)).1
      exact ⟨live_mapped hrt P.live.1 h, hf.1, fun h' ↦ hf.2.2 0 hT (LibcWitness.inScratch_of_lineTok h')⟩
    · exact hloc q (.inl (.inl (.inr (in_scratch hstk (h.in80 hstk)))))
  have hT4 : 4 * T < 2 ^ 64 := by
    have : workerBytes * T < 2 ^ 63 := Nat.lt_trans (hrt.2.1.2.2 _ P.live.2.1).2.2.2.1 (by decide)
    unfold workerBytes at this
    omega
  refine (entry_run hd ho (D := D) L hown hs E hprex hT4 htn ?_ ?_ ?_ ?_ hrest hLoc hK0 hKpx hrt').bind fun st h ↦ ?_
  · rw [hr0]
    exact ap _ _ (by decide) fun i hi ↦ (P.far _ (.inr (.inl (htp i hi)))).2
  · rw [hdi0]
    exact OnceWalk.apart_of_no_byte (by decide) (by decide) hnwP fun i hi hin ↦
      (P.apart _ ⟨P.two, .inl hin⟩).1 (htp i hi)
  · rw [hr0]
    exact ap _ _ (by decide) fun i hi ↦ (P.vtable _ (hvt i hi)).2.2.1
  · rw [hdi0]
    exact OnceWalk.apart_of_no_byte (by decide) (by decide) hnwP fun i hi hin ↦
      (P.vtable _ (hvt i hi)).2.2.2.1 ⟨P.two, .inl hin⟩
  rcases h with h | h
  swap
  · exact .done _ (.inl h)
  -- The site's wait, with no worker to wait for.
  obtain ⟨g1, g2, g3, g4, ⟨γ, hP, hR, hO⟩, hk, hmp⟩ := h
  have h0c : 0 < entryClosed := by unfold entryClosed; decide
  have hkc : ∀ q, slot q ∨ Counts (reg m .rdi) q → st.data.dmem.get? q = m.dmem.get? q := fun q h ↦ hk q (.inr (.inr h))
  have he0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0 := hen.of_agree fun i hi ↦
    hkc _ (.inr (.inl (LibcWitness.inRange_ofNat hi (by decide))))
  have hx0 : WordAt st.data.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0 := hex.of_agree fun i hi ↦
    hkc _ (.inr (.inr (LibcWitness.inRange_ofNat hi (by decide))))
  have hI := hq.enter _ st hJ0 rfl hr0 hdi0 (g1.trans hretx) (by rw [g2, hr0]) g3 g4 (fun q h ↦ hkc q (.inl h))
    (fun q h ↦ by rw [hkc q (.inr h)]; exact hcm q h) ⟨0, h0c, he0⟩
  refine (Eventually.beside (LibcWitness.site_run hq hI he0 hx0)).mono fun st' ⟨w1, w2, w3, w4⟩ ↦ .inr ⟨w1, w2, w3, γ, ?_, ?_⟩
  · exact rtAt_congr hR (fun q ho' ↦ w4 q fun h ↦ hO q (.inl h) ho') (fun b hb q hq' ↦ by
        by_cases hc : InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
        · exact w3.1.1.isSome_of_inRange hc
        · rw [w4 q hc]; exact live_mapped hR hb hq') fun l hl i hi ↦ w4 _ fun h ↦
      (P.far _ (.inl ⟨P.two, .inl (counts_pool (.inl h))⟩)).1.2.1 l hl i hi (by
        unfold InRange; rw [BitVec.sub_self]; decide)
  · refine hP 0 h0c _ ⟨?_, w3, fun q _ hnc ↦ w4 q fun h ↦ hnc (.inl h)⟩
    rintro q ⟨w, -, hw⟩
    have hsc := hown' q hw
    rw [w4 q fun h ↦ hpool q (counts_pool (.inl h)) (ret_of_scratch hsc), hmp q hsc,
      mapped_of_scratchRet hstk (ret_of_scratch hsc)]

end

/-- **The witness's runtime meets `OwnFixed`**: its library writes each block's size before the block. -/
theorem ownFixed_witness (B : Nat) : OwnFixed (LibcWitness.wrt B) :=
  fun _ _ _ ⟨_, h⟩ ⟨_, h'⟩ q ↦ (h.own_iff h' q).1

end

#guard_axioms ownFixed_witness
#guard_axioms drain_alone

end ProverAsm.Runtime.DrainWalk
