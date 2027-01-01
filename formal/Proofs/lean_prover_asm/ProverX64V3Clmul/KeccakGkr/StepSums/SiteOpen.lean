module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Dispatch
public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.X64.NoStop
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen

/-!
# `step_sums::<1>`'s dispatch in `open`: the site's certificates (x86-64)

- The window from the opening (directive 601, the store to `Pool::entry`) to `drain`'s call (613), with the wake loop (its cut, the read of a worker's
  flag, 860): the pool in R12, no slot of the frame (`QuietOpen` by `Open.quietOpen_view`).
- The wait from the call's return (614) to 631: `Pool::entry` closed, then `Pool::exited` read until all that joined have left (`sums_quiet`).
- `AtOpen.dispatchAt`, `AtOpen.sums`: from the site's state at the opening (`AtOpen`), the pool's dispatches (`ClaimDrains`) and the trampoline's proof, the whole
  dispatch: the buffer holds the model's `stepSums`.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code)

@[expose] public section

/-! ## The window -/

def openCert : Open.Cert := ⟨613, 860, [.rbp], [], [], [(".LOpenOpen_149", 849), (".LOpenOpen_150", 855), (".LOpenOpen_151", 859), (".LOpenOpen_104", 611), (".LOpenOpen_505", 3388)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : Open.St := Open.cutOf openCert code 60 601 (Open.openSt .r12 [] openCert)

/-- The callee-saved registers at `drain`'s call. -/
def openFin : Open.Vals := Open.finalsOf openCert code 60 [] openHead

/-! ## The wait -/

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 614).take 18

/-- The registers of known value. -/
def waitKn : List (Reg64 × Nat) := [(.r15, 2 ^ 63)]

/-- The checker's states of the wait. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .r12 [] waitCode 17 (Quiet.start waitKn)

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.r12, .ini .r12 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r12, []⟩

/-! ## The dispatch from its opening -/

/-- The site at the opening `o`, for the window's check: the pool `p`, the workers' array `wp`, the frame `F`, `S` bytes of stack for the claims. -/
def openCtx [Kraken.Labels] (S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := p
  wp := wp
  F := F
  T := T
  N := S + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem p 8)
  thr := thr
  C := openCert
  m := o

/-- **The sequential view of `drain`'s call** from the opening `o`: the generation one more, `Pool::entry` `0`, the call's return address. -/
def view [Host] (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (openCtx S T p wp F thr o).view openFin (Host.addrOf (k + 614)) o

/-- **The site at the opening**: what `open` must show at the store that opens the dispatch (directive 601), of its registers, the runtime and the
pool, at the opening `o` and at the view `view o` of the call. -/
structure AtOpen [Host] (k : Nat) (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (p wp F : BitVec 64) (y : Layout) (o : MachineState) : Prop where
  pc : o.pc = Host.addrOf (k + 601)
  rsp : reg o.data .rsp = F
  pool : reg o.data .r12 = p
  df : o.data.df = false
  room : S + drainFrame + 8 ≤ F.toNat
  budget : rt.budget ≤ S + drainFrame
  shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 v
  rtO : RtAt rt σ o.data.dmem
  live : PoolLive σ p wp T o.data.dmem
  array : WordAt o.data.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧ WordAt o.data.dmem (p + BitVec.ofNat 64 poolWorkersLen) 8 T
  poolN : NoWrap p poolBytes ∧ NoWrap wp (workerBytes * T) ∧ Apart p poolBytes wp (workerBytes * T)
  exited : WordAt o.data.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  cellEq : cell = tbs 0 + addrOf workerIdDtpoffLabel
  cells : CellsGot T tbs off
  tasks : CounterRoom T y.tasks 0
  pre : DrainPre S T (job y) cell 0 0 (view k S T p wp F σ.thr o.data)
  rtAt : RtAt rt σ (view k S T p wp F σ.thr o.data).dmem
  tls : TlsScratch σ T tbs off lines (view k S T p wp F σ.thr o.data).dmem
  loc : ∀ q, scratchRet (view k S T p wp F σ.thr o.data) (S + drainFrame) q → OffRt σ T tbs off lines q ∧ GotApart q 1
  there : PoolThere S T tbs off cell σ lines (job y) wp (view k S T p wp F σ.thr o.data)
  stk : ∀ q, InRange (F - 8#64 - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q → (o.data.dmem.get? q).isSome
  top : ∀ q, InRange F 8 q → (o.data.dmem.get? q).isSome
  bar : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem,
    BarFix (dispOf rt S T tbs off (job y) cell σ lines 0 (view k S T p wp F σ.thr o.data) slot (fun _ ↦ False) AtStop stk mem)
  /-- The job's memory at the call, its bytes off the pool's, the buffer zeros. -/
  inv : Inv y (view k S T p wp F σ.thr o.data).dmem
  bytes : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem,
    SiteBytes y (dispOf rt S T tbs off (job y) cell σ lines 0 (view k S T p wp F σ.thr o.data) slot (fun _ ↦ False) AtStop stk mem)
  zero : ∀ q, InRange y.buf (24 * y.N) q → (view k S T p wp F σ.thr o.data).dmem.get? q = some 0

/-- The site's states between the opening and the call. -/
def JO [Host] (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((openCtx S T p wp F thr o).seen openFin (Host.addrOf (k + 614)) o) openFin code k openHead 60 r st

end

public section

theorem open_check : Open.check openCert openFin code openHead 60 601 (Open.openSt .r12 [] openCert) = true := by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem open_pool : openFin.regs.lookup .r12 = some (.var 1) := by decide +kernel

theorem open_bit : openFin.regs.lookup .r15 = some (.lit 9223372036854775808) := by decide +kernel

theorem wait_check : Quiet.check .r12 [] waitCode 17 (Quiet.start waitKn) = true := by decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 17) && (decide (x.1 ≠ 17) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[17 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R12 and the closing bit in R15; `J` its states before the call. -/
theorem sums_quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok) (hbit : m.regs.get64 .r15 = BitVec.ofNat 64 (2 ^ 63))
    (hret : retOf m = Host.addrOf (k + 614)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + 631)) (Quiet.Inv (waitCtx p m) (k + 614) waitTable) := by
  refine Quiet.quietWait_of (K := waitCtx p m) (o := 17) (kn := waitKn) (Quiet.Frag.of_placed hp 614 18) hK hJ (fun r n h ↦ ?_) hret wait_check
  have e : waitKn.lookup r = if r = .r15 then some (2 ^ 63) else none := by cases r <;> rfl
  rw [e] at h
  split at h
  · rename_i hr
    cases h
    rw [hr]
    exact hbit
  · cases h

/-- **At `out`** the wait is over, and RSP and the pool's register are as the call left them. -/
theorem sums_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + 614) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 631)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r12 = m.regs.get64 .r12 ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 17) (Quiet.Frag.of_placed hp 614 18) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y hy ↦ hs.regs y (Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  have h1 : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  have h2 : st.data.regs.get64 .r12 = Quiet.Ctx.ini (waitCtx p m) .r12 + BitVec.ofNat 64 0 := hreg (.r12, .ini .r12 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h1
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right nofun] at h2
  exact ⟨h1, h2, hs.df⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {p wp F : BitVec 64} {y : Layout} {o : MachineState}

/-- **The site is a dispatch** for the pool's contract, from its opening to the end of its wait, for any set of stops `Stp` that a
dispatch may have. -/
theorem AtOpen.dispatchAtTo {Stp : MachineState → Prop} (hStp : StopsOk Stp) (h : AtOpen k rt S T tbs off cell σ lines p wp F y o)
    (hp : Placed code k) :
    DispatchAt rt S T tbs off (job y) cell σ lines wp o (view k S T p wp F σ.thr o.data) (waitCtx p (view k S T p wp F σ.thr o.data)).Slot
      (fun _ ↦ False) (Host.addrOf (k + 631)) (JO k S T p wp F σ.thr o.data)
      (Quiet.Inv (waitCtx p (view k S T p wp F σ.thr o.data)) (k + 614) waitTable) Stp := by
  let KO := openCtx S T p wp F σ.thr o.data
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) o.data.regs
  have hdi : reg (view k S T p wp F σ.thr o.data) .rdi = p := hvr.1
  have hsp : rspOf (view k S T p wp F σ.thr o.data) = F - 8#64 := hvr.2.1
  have hret : retOf (view k S T p wp F σ.thr o.data) = Host.addrOf (k + 614) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v →
      reg (view k S T p wp F σ.thr o.data) r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hpR : reg (view k S T p wp F σ.thr o.data) .r12 = p := hmr .r12 (.var 1) (by simp [Open.callee]) open_pool
  have hal : p.toNat % 128 = 0 := by rw [← hdi]; exact h.there.align
  obtain ⟨hpn, hwn, hap⟩ := h.poolN
  have hown : ∀ q, ¬ KO.In .own q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hK : KO.Ok := Open.ctx_ok_of (K := KO) h.rtO h.there hdi hsp rfl rfl hap (fun q hq ↦ (h.loc q hq).2) h.room
    (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil) fun q hq ↦ absurd hq (hown q)
  have hTb : 24 * T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hwn; omega
  have hMem : Open.Mem KO o.data.dmem := by
    refine Open.mem_of h.rtO h.live rfl hTb h.array.1 h.array.2 (fun q hq ↦ absurd hq (hown q)) h.stk h.top
  have hgen : Open.Bytes o.data.dmem p 8 KO.g0 := by
    have hw : WordAt o.data.dmem p 8 (wordOf o.data.dmem p 8) := ⟨fun i hi ↦ hMem.map .pool _ (inRange_ofNat (n := 640) (by omega) (by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r12 [] openCert) o.data :=
    Open.sat_open (K := KO) (pR := .r12) (ps := []) hMem h.rsp h.pool rfl hgen (fun _ ho ↦ absurd ho List.not_mem_nil)
      (fun _ ho ↦ absurd ho List.not_mem_nil) h.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  have hKS : ∀ q, ¬ (waitCtx p (view k S T p wp F σ.thr o.data)).Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hF16 : KO.F.toNat % 16 = 0 := by
    have h1 : (rspOf (view k S T p wp F σ.thr o.data)).toNat % 16 = 8 := h.pre.2.1
    have h2 := h.room
    rw [hsp, show (F - 8#64).toNat = F.toNat - 8 from KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1
    show F.toNat % 16 = 0
    omega
  have hopen := Open.quietOpen_view (K := KO) (σ := σ) (slot := (waitCtx p (view k S T p wp F σ.thr o.data)).Slot) (priv := fun _ ↦ False) hfrag hK
    open_check open_fixed h.pc hSat rfl rfl h.budget hal hF16 (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) h.shut
  have hKok : (waitCtx p (view k S T p wp F σ.thr o.data)).Ok := ⟨hpR, nofun, by
    show p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpn
    unfold poolExited
    omega, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  exact {
    pre := h.pre
    cellEq := h.cellEq
    rtAt := h.rtAt
    tls := h.tls
    cells := h.cells
    loc := fun q hq ↦ (h.loc q hq).1
    there := h.there
    room := h.tasks
    entry0 := by rw [hdi]; exact (Open.view_entry hK).wordAt (by decide)
    exited0 := by
      rw [hdi]
      refine h.exited.of_agree fun i hi ↦ Open.viewMem_off fun hs ↦ ?_
      have hin : KO.In .pool (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := by
        show InRange p poolBytes _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_ofNat (by unfold poolExited poolBytes; omega) (by decide)
      rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
      · exact absurd ho List.not_mem_nil
      · have hs : InRange (p + BitVec.ofNat 64 256) 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := hs
        unfold NoWrap poolBytes at hpn; unfold InRange poolExited at hs; bv_omega
      · have hs : InRange p 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := hs
        unfold NoWrap poolBytes at hpn; unfold InRange poolExited at hs; bv_omega
      · refine (h.there.far (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) (.inl ⟨h.there.two, .inl (by rw [hdi]; exact hin)⟩)).2 ?_
        · have hs : InRange (F - 8#64) 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := hs
          have hr := h.room
          unfold scratchRet; rw [hsp]
          unfold InRange at hs ⊢
          have := F.isLt
          bv_omega
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hdi]
      exact sums_quiet hp (Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 614)) o.data) (by
        show (reg (view k S T p wp F σ.thr o.data) .rdi).toNat % 128 = 0
        rw [hdi]; exact hal) hvr.1 hvr.2.1) hKok (hmr .r15 (.lit 9223372036854775808) (by simp [Open.callee]) open_bit) hret
    stops := hStp
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun stk mem ↦ (h.bar _ hKS stk mem).setStop }

/-- `AtOpen.dispatchAtTo` with each stop entry as a stop. -/
theorem AtOpen.dispatchAt (h : AtOpen k rt S T tbs off cell σ lines p wp F y o) (hp : Placed code k) :
    DispatchAt rt S T tbs off (job y) cell σ lines wp o (view k S T p wp F σ.thr o.data) (waitCtx p (view k S T p wp F σ.thr o.data)).Slot
      (fun _ ↦ False) (Host.addrOf (k + 631)) (JO k S T p wp F σ.thr o.data)
      (Quiet.Inv (waitCtx p (view k S T p wp F σ.thr o.data)) (k + 614) waitTable) AtStop :=
  h.dispatchAtTo stopsOk_all hp

/-- **The sums' dispatch at the site in `open`**: from the opening, the machine gets past the wait (directive 631) with the frame, the
pool's register and the buffer the model's `stepSums`; memory and the pool are as `DrainEnd` and `Woken` say. -/
theorem AtOpen.sums (h : AtOpen k rt S T tbs off cell σ lines p wp F y o) (hp : Placed code k) {kT : Nat}
    (hpT : Placed OpenStepSumsClosure03.code kT) (hF : FoldsPlaced) (hd : ClaimDrains rt S cell off) (hS : stackRoom L1 rt.budget S) (hK : y.K = 1)
    (htr : OpenStepSumsClosure03.code[0]? = some (.label y.tramp)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 631) ∧ reg st.data .rsp = F ∧ reg st.data .r12 = p ∧
      st.data.df = false ∧ (∃ j, Waited p j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (job y) 0 y.eff (LateFree σ wp T tbs) rt σ tbs off lines (view k S T p wp F σ.thr o.data)
        { view k S T p wp F σ.thr o.data with dmem := st.data.dmem } σ' lines') ∧
      Woken T wp σ.thr (view k S T p wp F σ.thr o.data).dmem st.data.dmem ∧
      y.sums.size = y.N ∧ ∀ e < y.N, ProverAsm.Statement.F192At (fun _ ↦ True) st.data.dmem (y.elA e) (y.sums.getD e 0)) o := by
  have hvr := Open.viewRegs_get (K := openCtx S T p wp F σ.thr o.data) (fin := openFin) o.data.regs
  have hdi : reg (view k S T p wp F σ.thr o.data) .rdi = p := hvr.1
  have hsp : rspOf (view k S T p wp F σ.thr o.data) = F - 8#64 := hvr.2.1
  have hKS : ∀ q, ¬ (waitCtx p (view k S T p wp F σ.thr o.data)).Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  refine (dispatch_sums StepSums.K1.tramp hd hpT (.inl rfl) hF hS y hK htr (h.dispatchAtTo stopsOk_none hp) h.inv
    (fun stk mem ↦ ⟨(h.bytes _ hKS stk mem).off, (h.bytes _ hKS stk mem).fixed⟩) h.zero).mono
    fun st hst ↦ hst.elim False.elim fun ⟨hpc, hI, hw, hE, hwk, hsz, hsum⟩ ↦ ?_
  obtain ⟨e1, e2, e3⟩ := sums_out hp hI hpc
  have hpR : reg (view k S T p wp F σ.thr o.data) .r12 = p := by
    refine (hvr.2.2 .r12 (by simp [Open.callee])).trans ?_
    unfold Open.Ctx.regV
    rw [open_pool]
    rfl
  rw [hdi] at hw
  exact ⟨hpc, by rw [show reg st.data .rsp = _ from e1, hsp, BitVec.sub_add_cancel], e2.trans hpR, e3, hw, hE, hwk, hsz, hsum⟩

end

end

#guard_axioms open_check
#guard_axioms sums_quiet
#guard_axioms sums_out
#guard_axioms AtOpen.dispatchAtTo
#guard_axioms AtOpen.sums

end ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen
