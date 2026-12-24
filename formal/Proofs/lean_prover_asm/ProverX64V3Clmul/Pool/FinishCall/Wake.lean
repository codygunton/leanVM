module

public import ProverX64V3Clmul.Pool.FinishCall.Pub

/-!
# The fixups' job's publication in `segments::run`: the wake loop (x86-64)

From the wake loop's setup (`L616`, directive `4191`), RBP the pool `p`, RBX `24 T`: R14 the workers'
array `wp`, RBX `24 (T - 1)`, R15 `24 t` at worker `t + 1`'s head (`4200`, `WHead`). A worker parked
and started (`4207`, `WPark`) has its thread's parker word exchanged with `1` and, where it was `-1`,
a futex wake through `syscall`'s GOT slot (`FutexWakeSpec`, on `Sw` bytes of stack). Past the last
worker, at `drain`'s call (`L591`, `3772`, `WDone`).

The memory changes only at the started workers' parker words and the futex wake's stack (`Woken`,
of `Runtime.Publish`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Trace (eval_load add_apply add_ofNat_zero add_ofInt_zero ofNat_toNat'
  load_eq_wordOf' wordOf_lt' apart_of_not_inRange apart_symm get?_of_unwritten)
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll)

@[expose] public section

/-! ## The futex wake's stack -/

/-- The futex wake's stack: `Sw` bytes below the return slot at `R - 8`, and the slot. -/
def wakeSt (R : BitVec 64) (Sw : Nat) : BitVec 64 → Prop :=
  InRange (R - 8#64 - BitVec.ofNat 64 Sw) (Sw + 8)

theorem FrameFit.wakeSt_toNat {S Sw : Nat} {R : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) :
    (R - 8#64 - BitVec.ofNat 64 Sw).toNat = R.toNat - 8 - Sw := by
  have h1 := hF.fb
  have h4 := hF.lo
  have hsw' : Sw % 2 ^ 64 = Sw := Nat.mod_eq_of_lt (by have := R.isLt; omega)
  rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat, hsw']
  omega

theorem wakeSt_stk {S Sw : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) (h : wakeSt R Sw q) :
    stk R S q := by
  have h2 := hF.stkBase
  have h3 := hF.hi
  have h4 := hF.lo
  have e := hF.wakeSt_toNat hsw
  have := q.isLt
  unfold wakeSt stk InRange at *
  rw [BitVec.toNat_sub, e] at h
  rw [BitVec.toNat_sub, h2]
  omega

/-- The return slot's bytes are the wake's stack. -/
theorem ret_wakeSt {S Sw : Nat} {R q : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S)
    (h8 : (q - (R - 8#64)).toNat < 8) : wakeSt R Sw q := by
  have h1 := hF.fb
  have h3 := hF.hi
  have h4 := hF.lo
  have e := hF.wakeSt_toNat hsw
  have := q.isLt
  unfold wakeSt InRange
  rw [BitVec.toNat_sub, e]
  rw [BitVec.toNat_sub, h1] at h8
  omega

/-- The frame's words at `R + o` are above the futex wake's stack. -/
theorem not_wakeSt_off {S Sw : Nat} {R : BitVec 64} (hF : FrameFit S R) (hsw : Sw ≤ S) {o : Nat}
    (ho : o < 2448) : ¬ wakeSt R Sw (R + BitVec.ofNat 64 o) := by
  have h3 := hF.hi
  have h4 := hF.lo
  have e := hF.wakeSt_toNat hsw
  unfold wakeSt InRange
  rw [BitVec.toNat_sub, e, hF.off_toNat ho]
  omega

/-! ## The loop's states -/

section
variable [Kraken.Labels]

/-- What the wake loop takes, its start's memory `d1`: the frame's place, the futex wake's stack
within `S`; the pool's array and parker words (`WakeOk`) mapped and apart from the stack; `24 T` a
word; `syscall`'s GOT slot in place, apart from the stack, the array and the parker words. -/
structure WCtx (S Sw : Nat) (R p wp : BitVec 64) (T : Nat) (d1 : DataMem) : Prop where
  frame : FrameFit S R
  sw : Sw ≤ S
  wake : WakeOk p wp T d1
  arrMapped : Mapped d1 wp (workerBytes * T)
  lowMapped : ∀ q, stk R S q → (d1.get? q).isSome
  arrLow : ∀ q, InRange wp (workerBytes * T) q → ¬ stk R S q
  parkLow : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → ∀ j < 4,
    ¬ stk R S (parkerOf d1 wp i + BitVec.ofNat 64 j)
  parkMapped : ∀ i < T, WordAt d1 (onceAddr wp i) 4 0 → Mapped d1 (parkerOf d1 wp i) 4
  t24 : 24 * T < 2 ^ 64
  gotW : WordAt d1 (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat
  gotNw : NoWrap (gotAddr "syscall") 8
  gotLow : ∀ i < 8, ¬ stk R S (gotAddr "syscall" + BitVec.ofNat 64 i)
  gotArr : ∀ i < 8, ¬ InRange wp (workerBytes * T) (gotAddr "syscall" + BitVec.ofNat 64 i)
  gotPark : ∀ i < 8, ¬ Parkers wp T d1 (gotAddr "syscall" + BitVec.ofNat 64 i)

end

section
variable [Host]

/-- Worker `t + 1`'s head (`4200`), R15 `24 t`: memory woken from `d1`. -/
def WHead (k : Nat) (W : WakeCode) (R p wp : BitVec 64) (T Sw t : Nat) (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + W.head) ∧ t + 1 < T ∧ reg st.data .rsp = R ∧ st.data.df = false ∧
    reg st.data .r15 = BitVec.ofNat 64 (24 * t) ∧ reg st.data .rbx = BitVec.ofNat 64 (24 * (T - 1)) ∧
    reg st.data .r14 = wp ∧ reg st.data .rbp = p ∧ reg st.data .r13 = 0#64 ∧
    Woken wp T (wakeSt R Sw) d1 st.data.dmem

/-- Worker `t + 1` parked and started (`4207`). -/
def WPark (k : Nat) (W : WakeCode) (R p wp : BitVec 64) (T Sw t : Nat) (d1 : DataMem) (st : MachineState) : Prop :=
  WHead k W R p wp T Sw t d1 ⟨st.data, Host.addrOf (k + W.head)⟩ ∧ st.pc = Host.addrOf (k + W.park) ∧
    WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0

/-- The workers woken, at `drain`'s call (`L591`, `3772`). -/
def WDone (k : Nat) (W : WakeCode) (R p wp : BitVec 64) (T Sw : Nat) (d1 : DataMem) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + W.done) ∧ reg st.data .rsp = R ∧ st.data.df = false ∧
    reg st.data .rbp = p ∧ reg st.data .r13 = 0#64 ∧ Woken wp T (wakeSt R Sw) d1 st.data.dmem

end

/-! ## The loop -/

section
variable [Host]

/-- **The wake loop's setup** (`4191`): the workers' array, to worker 1. -/
theorem wake0 {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (W : WakeCode) {S Sw : Nat} {R p wp : BitVec 64}
    {T n : Nat} {d : DataMem} {st : MachineState} (hT2 : 2 ≤ T) (hpc : st.pc = Host.addrOf (k + W.setup))
    {lo : Nat} {vt : Label} (h : LockOut lo vt R p wp T n d st.data) (hc : WCtx S Sw R p wp T st.data.dmem)
    (hpool : Mapped st.data.dmem p poolBytes ∧ NoWrap p poolBytes) :
    Eventually (step1 Host.exe) (WHead k W R p wp T Sw 0 st.data.dmem) st := by
  let env : Env := { Env.ofMachine st.data [(p, poolBytes)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨hpool, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env wake0S st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rbp = p + BitVec.ofInt 64 0
    rw [h.rbp, add_ofInt_zero]
  obtain ⟨hbx, h14, h15, hmem, hbp, hk⟩ := W.w0_S
  refine walk_then hp W.w0_eq hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
  have hd : d'.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
  have hkeep : ∀ r ∈ [Reg64.rsp, .r12, .r13], reg d' r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk hr
  refine .done _ ⟨hpc', by omega, (hkeep .rsp (by simp)).trans h.rsp, hm'.df.trans h.df,
    hm'.regs .r15 _ h15, ?_, ?_, (hm'.regs .rbp _ hbp).trans (by
      show p + BitVec.ofInt 64 0 = p; rw [add_ofInt_zero]), (hkeep .r13 (by simp)).trans h.r13,
    by rw [hd]; exact Woken.refl _ _ _ _⟩
  · refine (hm'.regs .rbx _ hbx).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data .rbx) = _
    rw [h.rbx, ProverX64V3Clmul.Trace.add_apply]
    have := hc.t24
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · refine (hm'.regs .r14 _ h14).trans ?_
    show env.load 0 576 8 = wp
    rw [eval_load (v := wp.toNat) h.workers, ofNat_toNat']

/-- **Worker `t + 1`'s head**: not parked or not started, to the next worker or past the last;
parked and started, to its wake. -/
theorem wake_head {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (W : WakeCode) {S Sw : Nat} {R p wp : BitVec 64}
    {T t : Nat} {d1 : DataMem} (hc : WCtx S Sw R p wp T d1) {st : MachineState}
    (h : WHead k W R p wp T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead k W R p wp T Sw (t + 1) d1 st' ∨
      WPark k W R p wp T Sw t d1 st' ∨ WDone k W R p wp T Sw d1 st') st := by
  obtain ⟨hpc, ht, hrsp, hdf, hr15, hrbx, hr14, hrbp, hr13, hwk⟩ := h
  have hst : ∀ q, wakeSt R Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.arrLow q hin (wakeSt_stk hc.frame hc.sw hq)
  have harr := hwk.array hc.wake hst
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    exact hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
  let env : Env := { Env.ofMachine st.data [(wAddr wp (t + 1), 24)] with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro (env := env) ⟨⟨hbm, wAddr_noWrap ht hc.wake.array⟩, trivial⟩
    fun r r' b b' m m' hr hne h1 ↦ by
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
  have hm0 : Match env wakeS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .r15) = wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
    rw [hr14, hr15, ProverX64V3Clmul.Trace.add_apply, wAddr_alias]
  have c_end : cEnd.eval env = decide (t + 2 = T) := end_eval (r := .r15) hc.t24 ht hrbx hr15
  obtain ⟨h15a, hma, hka, h15b, hmb, hkb, hmc, hkc⟩ := W.wH_S
  have keep : ∀ {S' : SState} {d : MachineData}, Match env S' d → keepsAll S' wakeKeep = true →
      ∀ r ∈ wakeKeep, reg d r = reg st.data r :=
    fun hm hk r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr
  have done : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      keepsAll S' wakeKeep = true → d.pc = Host.addrOf (k + W.done) → WDone k W R p wp T Sw d1 d :=
    fun hm hmem hk hpc' ↦ ⟨hpc', (keep hm hk .rsp (by simp [wakeKeep])).trans hrsp, hm.df.trans hdf,
      (keep hm hk .rbp (by simp [wakeKeep])).trans hrbp, (keep hm hk .r13 (by simp [wakeKeep])).trans hr13,
      by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  have next : ∀ {S' : SState} {d : MachineState}, Match env S' d.data → S'.mem = [] →
      keepsAll S' wakeKeep = true → S'.reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) →
      d.pc = Host.addrOf (k + W.head) → t + 2 ≠ T → WHead k W R p wp T Sw (t + 1) d1 d :=
    fun hm hmem hk h15 hpc' hne ↦ ⟨hpc', by omega, (keep hm hk .rsp (by simp [wakeKeep])).trans hrsp,
      hm.df.trans hdf, (hm.regs .r15 _ h15).trans (cnt_next hr15),
      (keep hm hk .rbx (by simp [wakeKeep])).trans hrbx, (keep hm hk .r14 (by simp [wakeKeep])).trans hr14,
      (keep hm hk .rbp (by simp [wakeKeep])).trans hrbp, (keep hm hk .r13 (by simp [wakeKeep])).trans hr13,
      by rw [hm.dmem_eq_ro hwf hmem]; exact hwk⟩
  refine walk_then hp W.wH_eq hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' hma hka hpc')))
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    exact .done _ (.inl (next hm' hma hka h15a hpc' (of_decide_eq_false hc1)))
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inr (done hm' hmb hkb hpc')))
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    exact .done _ (.inl (next hm' hmb hkb h15b hpc' (of_decide_eq_false hc1)))
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmc
    -- The worker's `Once` word is `0`.
    set w := wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 8) 4 with hw
    have hw32 : w < 2 ^ 32 := wordOf_lt' _ _ 4
    have hL : env.load 0 8 4 = BitVec.ofNat 64 w := load_eq_wordOf' env 0 8 4
    have hc1' : (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 0 8 4) (env.load 0 8 4))
        (BitVec.ofNat 64 0)) = false := hc1
    rw [hL, and32_self_apply hw32, eq32_ofNat_apply hw32 (by decide)] at hc1'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1'
    have honce : WordAt st.data.dmem (onceAddr wp (t + 1)) 4 0 := by
      have e : onceAddr wp (t + 1) = wAddr wp (t + 1) + BitVec.ofNat 64 8 := by
        rw [wAddr, add_ofNat_add_ofNat]; rfl
      rw [e]
      exact ⟨fun i hi ↦ by rw [add_ofNat_add_ofNat]; exact hbm _ (by omega), hc1'⟩
    have hk' : ∀ r ∈ Reg64.r15 :: wakeKeep, reg d r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkc hr
    refine .done _ (.inr (.inl ⟨⟨rfl, ht, (hk' .rsp (by simp [wakeKeep])).trans hrsp, hm'.df.trans hdf,
      (hk' .r15 (by simp)).trans hr15, (hk' .rbx (by simp [wakeKeep])).trans hrbx,
      (hk' .r14 (by simp [wakeKeep])).trans hr14, (hk' .rbp (by simp [wakeKeep])).trans hrbp,
      (hk' .r13 (by simp [wakeKeep])).trans hr13, by rw [hd]; exact hwk⟩, hpc', by rw [hd]; exact honce⟩))

/-- **A parked started worker's wake**: its parker word exchanged with `1` and, where it was `-1`, a
futex wake (`FutexWakeSpec`); to the next worker or past the last. -/
theorem wake_park {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (W : WakeCode) {S Sw : Nat} {R p wp : BitVec 64}
    {T t : Nat} {d1 : DataMem} (hc : WCtx S Sw R p wp T d1) (hwake : FutexWakeSpec Sw)
    {st : MachineState} (h : WPark k W R p wp T Sw t d1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ WHead k W R p wp T Sw (t + 1) d1 st' ∨
      WDone k W R p wp T Sw d1 st') st := by
  obtain ⟨⟨-, ht, hrsp, hdf, hr15, hrbx, hr14, hrbp, hr13, hwk⟩, hpc, honce⟩ := h
  have hF := hc.frame
  have hst : ∀ q, wakeSt R Sw q → ¬ InRange wp (workerBytes * T) q := fun q hq hin ↦
    hc.arrLow q hin (wakeSt_stk hF hc.sw hq)
  have harr := hwk.array hc.wake hst
  have honce1 : WordAt d1 (onceAddr wp (t + 1)) 4 0 := once_congr ht (fun q hq ↦ (harr q hq).symm) honce
  have hpk : parkerOf st.data.dmem wp (t + 1) = parkerOf d1 wp (t + 1) := parkerOf_congr ht harr
  obtain ⟨hpkNw, hpkA⟩ := hc.wake.parker (t + 1) ht honce1
  have hpkLow := hc.parkLow (t + 1) ht honce1
  have hpkMap := hc.parkMapped (t + 1) ht honce1
  rw [← hpk] at hpkNw hpkA hpkLow hpkMap
  set pk := parkerOf st.data.dmem wp (t + 1) with hpkdef
  -- `syscall`'s GOT slot, as at the loop's start.
  have hgot : WordAt st.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hc.gotW.of_agree fun i hi ↦ hwk.2 _ fun h ↦ h.elim (hc.gotPark i hi)
      fun hs ↦ hc.gotLow i hi (wakeSt_stk hF hc.sw hs)
  have hbm : Mapped st.data.dmem (wAddr wp (t + 1)) 24 := fun i hi ↦ by
    rw [harr _ (wAddr_inRange ht hi), wAddr, add_ofNat_add_ofNat]
    exact hc.arrMapped (workerBytes * (t + 1) + i) (by
      have : workerBytes * (t + 1 + 1) ≤ workerBytes * T := Nat.mul_le_mul_left _ ht
      rw [Nat.mul_succ] at this; unfold workerBytes at *; omega)
  let env : Env := { Env.ofMachine st.data [(R - 8#64, 2456), (wAddr wp (t + 1), 24), (pk, 4),
    (gotAddr "syscall", 8)] (fun _ ↦ 0) (Host.addrOf (k + W.back)).toBitVec with roRegions := [1, 3] }
  have h01 : Apart (R - 8#64) 2456 (wAddr wp (t + 1)) 24 :=
    hF.apart (by decide) fun i hi ↦ hc.arrLow _ (wAddr_inRange ht hi)
  have h02 : Apart (R - 8#64) 2456 pk 4 := hF.apart (by decide) fun i hi ↦ hpkLow i hi
  have h03 : Apart (R - 8#64) 2456 (gotAddr "syscall") 8 := hF.apart (by decide) hc.gotLow
  have h21 : Apart pk 4 (wAddr wp (t + 1)) 24 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have := (hpkA ((wAddr wp (t + 1) + BitVec.ofNat 64 i) - pk).toNat hin).2
      rw [addr_of_sub'] at this
      exact this (wAddr_inRange ht hi)
  have h23 : Apart pk 4 (gotAddr "syscall") 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      hc.gotPark i hi ⟨t + 1, ht, honce1, by rw [← hpk]; exact hin⟩
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hwk.1 _ (hc.lowMapped _ (hF.frame_stk hi)), hF.noWrap⟩,
      ⟨hbm, wAddr_noWrap ht hc.wake.array⟩, ⟨fun i hi ↦ hwk.1 _ (hpkMap i hi), hpkNw⟩,
      ⟨hgot.1, hc.gotNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr02 : r = 0 ∨ r = 2 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr02 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h02
      · exact h21
      · exact h23
  have hm0 : Match env parkS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = R - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, rsp8]
    · show BinOp.apply .add .W64 (reg st.data .r14) (reg st.data .r15) =
        wAddr wp (t + 1) + BitVec.ofInt 64 (-24)
      rw [hr14, hr15, ProverX64V3Clmul.Trace.add_apply, wAddr_alias]
    · show env.load 1 0 8 = pk + BitVec.ofInt 64 (-40)
      rw [load_eq_wordOf']
      show BitVec.ofNat 64 (wordOf st.data.dmem (wAddr wp (t + 1) + BitVec.ofNat 64 0) 8) =
        parkerOf st.data.dmem wp (t + 1) + BitVec.ofInt 64 (-40)
      rw [add_ofNat_zero]
      unfold parkerOf
      rw [BitVec.add_assoc, show BitVec.ofNat 64 threadParker + BitVec.ofInt 64 (-40) = 0#64 by decide,
        BitVec.add_zero]
  have c_end : cEnd.eval env = decide (t + 2 = T) := end_eval (r := .r15) hc.t24 ht hrbx hr15
  obtain ⟨hs0, h15a, hmem0, hk0, hs1, hdi1, hdx1, hmem1, hk1⟩ := W.wP_S
  obtain ⟨hw0, hw1⟩ := W.wP_W
  have keep0 : ∀ {d : MachineData}, Match env W.p0 d →
      ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], reg d r = reg st.data r :=
    fun hm r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk0 hr
  -- The exchange: the parker word written, nothing else.
  have xchg : ∀ {d : MachineData}, Match env W.p0 d → Woken wp T (wakeSt R Sw) d1 d.dmem := fun hm ↦
    Woken.step hwk hc.wake hst ht honce (hm.kept_ro hwf) fun q hq ↦
      get?_of_unwritten hm hwf hw0 fun r hr b sz hb hin ↦ by
        rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin)
  refine walk_then hp W.wP_eq hwf ⟨trivial, trivial, rfl, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ (.inr ⟨hpc', (hm'.regs .rsp _ hs0).trans (rsp8 R), hm'.df.trans hdf,
      (keep0 hm' .rbp (by simp)).trans hrbp, (keep0 hm' .r13 (by simp)).trans hr13, xchg hm'⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_end] at hc1
    have := of_decide_eq_false hc1
    exact .done _ (.inl ⟨hpc', by omega, (hm'.regs .rsp _ hs0).trans (rsp8 R), hm'.df.trans hdf,
      (hm'.regs .r15 _ h15a).trans (cnt_next hr15), (keep0 hm' .rbx (by simp)).trans hrbx,
      (keep0 hm' .r14 (by simp)).trans hr14, (keep0 hm' .rbp (by simp)).trans hrbp,
      (keep0 hm' .r13 (by simp)).trans hr13, xchg hm'⟩)
  · -- The futex wake.
    rintro ⟨dm, pcm⟩ ⟨hm', -, hpc'⟩
    have hwin : ∀ w ∈ W.p1.mem, w.r = 0 → w.off + w.n ≤ 8 := by rw [hmem1]; decide
    have hwm : Woken wp T (wakeSt R Sw) d1 dm.dmem :=
      Woken.step hwk hc.wake hst ht honce (hm'.kept_ro hwf) fun q hq ↦
        frame_same hm' hwf rfl (rs := [2]) hw1 (P := fun i ↦ i < 8)
          (fun i hi hP ↦ findWrite_none fun w hw hr ↦ by have := hwin w hw hr; omega)
          (fun _ hP ↦ hq (.inr (ret_wakeSt hF hc.sw hP)))
          (fun r hr b sz hb hin ↦ by
            rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq (.inl hin))
    have hrspm : rspOf dm = R - 8#64 := (hm'.regs .rsp (.ptr 0 0) hs1).trans (add_ofInt_zero _)
    have ht15 : Int64.ofBitVec ((Sym.load 3 0 8).eval env) = Kraken.label! "syscall" := by
      show Int64.ofBitVec (env.load 3 0 8) = _
      rw [eval_load (v := (Kraken.label! "syscall").toBitVec.toNat)
        (by show WordAt st.data.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 _
            rw [add_ofNat_zero]; exact hgot), ofNat_toNat']
      rfl
    have hfb := hF.fb
    have hlo := hF.lo
    have hhi := hF.hi
    have hsw := hc.sw
    have hstk : StackOk dm Sw := by
      refine ⟨by rw [hrspm, hfb]; omega, by rw [hrspm, hfb]; omega, fun i hi ↦ ?_⟩
      rw [hrspm]
      exact hwm.1 _ (hc.lowMapped _ (wakeSt_stk hF hc.sw (inRange_add (by omega) hi)))
    have hrdi : (reg dm .rdi).toNat = 202 := by rw [show reg dm .rdi = _ from hm'.regs .rdi _ hdi1]; rfl
    have hrdx : (reg dm .rdx).toNat = 129 := by rw [show reg dm .rdx = _ from hm'.regs .rdx _ hdx1]; rfl
    refine callAt_leaf (env := env) hpc' (l := "syscall") ht15 hwake
      ⟨⟨hstk, hrdi, .inr hrdx⟩, hm'.df.trans hdf⟩ fun st2 hpc2 hrsp2 hq ↦ ?_
    obtain ⟨⟨hso, hsv⟩, hdf2⟩ := hq
    have hw2 : Woken wp T (wakeSt R Sw) d1 st2.data.dmem := hwm.of_st hsv.2 fun q hq' ↦ hso q fun hs ↦ hq' (by
      unfold scratch at hs
      rw [hrspm] at hs
      unfold wakeSt InRange at *
      omega)
    have hk : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st2.data r = reg st.data r :=
      fun r hr ↦ (hsv.1 r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
        (reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk1 hr)
    have hrsp2' : reg st2.data .rsp = R := by
      show rspOf st2.data = R
      rw [hrsp2, hrspm, BitVec.sub_add_cancel]
    let env2 : Env := Env.ofMachine st2.data []
    have c_end2 : cEnd.eval env2 = decide (t + 2 = T) := end_eval (r := .r15) hc.t24 ht ((hk .rbx (by simp)).trans hrbx)
      ((hk .r15 (by simp)).trans hr15)
    obtain ⟨h15o, hmo, hko⟩ := W.wO_S
    have hwf2 := (Env.wf_nil st2.data).toWFRo
    refine walk_then hp W.wO_eq hwf2 ⟨trivial, trivial, trivial⟩ hpc2 (match_nil st2.data)
      ⟨?_, ?_, trivial⟩
    · rintro st3 ⟨hm3, -, hpc3⟩
      have hd3 := hm3.dmem_eq_ro hwf2 hmo
      have hk3 : ∀ r ∈ wakeKeep, reg st3.data r = reg st2.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hko hr
      exact .done _ (.inr ⟨hpc3, (hk3 .rsp (by simp [wakeKeep])).trans hrsp2', hm3.df.trans hdf2,
        (hk3 .rbp (by simp [wakeKeep])).trans ((hk .rbp (by simp)).trans hrbp),
        (hk3 .r13 (by simp [wakeKeep])).trans ((hk .r13 (by simp)).trans hr13), by rw [hd3]; exact hw2⟩)
    · rintro st3 ⟨hm3, ⟨hc1, -⟩, hpc3⟩
      rw [c_end2] at hc1
      have := of_decide_eq_false hc1
      have hd3 := hm3.dmem_eq_ro hwf2 hmo
      have hk3 : ∀ r ∈ wakeKeep, reg st3.data r = reg st2.data r :=
        fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hko hr
      exact .done _ (.inl ⟨hpc3, by omega, (hk3 .rsp (by simp [wakeKeep])).trans hrsp2', hm3.df.trans hdf2,
        (hm3.regs .r15 _ h15o).trans (cnt_next ((hk .r15 (by simp)).trans hr15)),
        (hk3 .rbx (by simp [wakeKeep])).trans ((hk .rbx (by simp)).trans hrbx),
        (hk3 .r14 (by simp [wakeKeep])).trans ((hk .r14 (by simp)).trans hr14),
        (hk3 .rbp (by simp [wakeKeep])).trans ((hk .rbp (by simp)).trans hrbp),
        (hk3 .r13 (by simp [wakeKeep])).trans ((hk .r13 (by simp)).trans hr13), by rw [hd3]; exact hw2⟩)

/-- **The wake loop**, from worker `t + 1`: past the last worker, at `drain`'s call. -/
theorem wake_loop {k : Nat} (hp : Placed Execute.SegmentsRun.code k) (W : WakeCode) {S Sw : Nat} {R p wp : BitVec 64}
    {T : Nat} {d1 : DataMem} (hc : WCtx S Sw R p wp T d1) (hwake : FutexWakeSpec Sw) :
    ∀ m t, T - t = m → ∀ st, WHead k W R p wp T Sw t d1 st →
      Eventually (step1 Host.exe) (WDone k W R p wp T Sw d1) st := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t hm st h
    have ht := h.2.1
    refine Eventually.bind (wake_head hp W hc h) fun st1 h1 ↦ ?_
    rcases h1 with h1 | h1 | h1
    · exact ih _ (by omega) (t + 1) rfl st1 h1
    · refine Eventually.bind (wake_park hp W hc hwake h1) fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact ih _ (by omega) (t + 1) rfl st2 h2
      · exact .done _ h2
    · exact .done _ h1

end

end

end ProverX64V3Clmul.Pool.FinishCall
