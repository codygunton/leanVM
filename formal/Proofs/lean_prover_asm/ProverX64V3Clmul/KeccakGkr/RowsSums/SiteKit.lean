module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Dispatch
public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.X64.NoStop
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen

/-!
# A dispatch in `open`, by its certificate (x86-64)

`open` opens a dispatch, calls `drain` and waits by one piece of code, compiled once for each job: the pool in R12, no slot of the frame.
- `Site`: where the piece is: the window from the opening (the store to `Pool::entry`) to `drain`'s call, with the wake loop, and the length of the
  wait; `Site.Ok`: its checks (`decide +kernel` proves them for a site);
- `AtOpen`: the site's state at the opening, for the job `J`; `AtOpen.dispatchAt`: then it is a dispatch for the pool's contract, from its opening to
  the end of its wait; `site_end`: there RSP and the pool's register are as at the opening.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code)

@[expose] public section

/-- A dispatch's piece of code: the window's certificate, the opening's directive, and the wait's length. -/
structure Site where
  C : Open.Cert
  o : Nat
  n : Nat

variable (P : Site)

/-- The directive after `drain`'s call. -/
def Site.ret : Nat := P.C.call + 1

/-- The directive past the wait. -/
def Site.out : Nat := P.ret + P.n

/-- At the read of a worker's flag. -/
def Site.head : Open.St := Open.cutOf P.C code 60 P.o (Open.openSt .r12 [] P.C)

/-- The callee-saved registers at `drain`'s call. -/
def Site.fin : Open.Vals := Open.finalsOf P.C code 60 [] P.head

/-- The wait's directives. -/
def Site.wait : List Directive := (code.drop P.ret).take (P.n + 1)

/-- The checker's states of the wait. -/
def Site.table : List (Nat × Quiet.AS) := Quiet.table .r12 [] P.wait P.n (Quiet.start [])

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
  C := P.C
  m := o

/-- **The sequential view of `drain`'s call** from the opening `o`: the generation one more, `Pool::entry` `0`, the call's return address. -/
def view [Host] (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (openCtx P S T p wp F thr o).view P.fin (Host.addrOf (k + P.ret)) o

/-- **The site at the opening**: what `open` must show at the store that opens the dispatch , of its registers, the runtime and the
pool, at the opening `o` and at the view `view o` of the call. -/
structure AtOpen [Host] (k : Nat) (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (p wp F : BitVec 64) (J : Job) (o : MachineState) : Prop where
  pc : o.pc = Host.addrOf (k + P.o)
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
  tasks : CounterRoom T J.tasks 0
  pre : DrainPre S T J cell 0 0 (view P k S T p wp F σ.thr o.data)
  rtAt : RtAt rt σ (view P k S T p wp F σ.thr o.data).dmem
  tls : TlsScratch σ T tbs off lines (view P k S T p wp F σ.thr o.data).dmem
  loc : ∀ q, scratchRet (view P k S T p wp F σ.thr o.data) (S + drainFrame) q → OffRt σ T tbs off lines q ∧ GotApart q 1
  there : PoolThere S T tbs off cell σ lines J wp (view P k S T p wp F σ.thr o.data)
  stk : ∀ q, InRange (F - 8#64 - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q → (o.data.dmem.get? q).isSome
  top : ∀ q, InRange F 8 q → (o.data.dmem.get? q).isSome
  bar : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem,
    BarFix (dispOf rt S T tbs off J cell σ lines 0 (view P k S T p wp F σ.thr o.data) slot (fun _ ↦ False) AtStop stk mem)

/-- The site's states between the opening and the call. -/
def JO [Host] (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((openCtx P S T p wp F thr o).seen P.fin (Host.addrOf (k + P.ret)) o) P.fin code k P.head 60 r st

/-- The site's checks. -/
structure Site.Ok : Prop where
  check : Open.check P.C P.fin code P.head 60 P.o (Open.openSt .r12 [] P.C) = true
  fixed : P.fin.fixed P.C = true
  pool : P.fin.regs.lookup .r12 = some (.var 1)
  quiet : Quiet.check .r12 [] P.wait P.n (Quiet.start []) = true
  /-- At the end the wait is over, and those registers are as at the call. -/
  regs : P.table.all (fun x ↦ decide (x.1 ≤ P.n) && (decide (x.1 ≠ P.n) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true
  last : Quiet.isInstr P.wait[P.n - 1]? = true
  /-- No slot of the frame. -/
  own : P.C.own = []
  rd : P.C.rd = []
  wr : P.C.wr = []

end

public section

variable {P : Site}

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R12 and the closing bit in R15; `J` its states before the call. -/
theorem quiet_wait (hP : P.Ok) (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok) (hret : retOf m = Host.addrOf (k + P.ret)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + P.out)) (Quiet.Inv (waitCtx p m) (k + P.ret) P.table) := by
  rw [show k + P.out = k + P.ret + P.n from (Nat.add_assoc _ _ _).symm]
  exact Quiet.quietWait_of (K := waitCtx p m) (o := P.n) (kn := []) (Quiet.Frag.of_placed hp P.ret (P.n + 1)) hK hJ (fun r n h ↦ by cases h) hret hP.quiet

/-- **At `out`** the wait is over, and RSP and the pool's register are as the call left them. -/
theorem wait_out (hP : P.Ok) (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + P.ret) P.table st)
    (hpc : st.pc = Host.addrOf (k + P.out)) :
    rspOf st.data = rspOf m + 8#64 ∧ st.data.regs.get64 .r12 = m.regs.get64 .r12 ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp hP.regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := P.n) (Quiet.Frag.of_placed hp P.ret (P.n + 1)) h
    (by rw [hpc, show k + P.out = k + P.ret + P.n from (Nat.add_assoc _ _ _).symm])
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hP.last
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
  {lines : Nat → BitVec 64 × Nat} {p wp F : BitVec 64} {J : Job} {o : MachineState}

/-- **The site is a dispatch** for the pool's contract, from its opening to the end of its wait, for any set of stops `Stp` that a
dispatch may have. -/
theorem AtOpen.dispatchAtTo {Stp : MachineState → Prop} (hStp : StopsOk Stp) (h : AtOpen P k rt S T tbs off cell σ lines p wp F J o) (hP : P.Ok)
    (hp : Placed code k) :
    DispatchAt rt S T tbs off J cell σ lines wp o (view P k S T p wp F σ.thr o.data) (waitCtx p (view P k S T p wp F σ.thr o.data)).Slot
      (fun _ ↦ False) (Host.addrOf (k + P.out)) (JO P k S T p wp F σ.thr o.data)
      (Quiet.Inv (waitCtx p (view P k S T p wp F σ.thr o.data)) (k + P.ret) P.table) Stp := by
  let KO := openCtx P S T p wp F σ.thr o.data
  have hvr := Open.viewRegs_get (K := KO) (fin := P.fin) o.data.regs
  have hdi : reg (view P k S T p wp F σ.thr o.data) .rdi = p := hvr.1
  have hsp : rspOf (view P k S T p wp F σ.thr o.data) = F - 8#64 := hvr.2.1
  have hret : retOf (view P k S T p wp F σ.thr o.data) = Host.addrOf (k + P.ret) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → P.fin.regs.lookup r = some v →
      reg (view P k S T p wp F σ.thr o.data) r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hpR : reg (view P k S T p wp F σ.thr o.data) .r12 = p := hmr .r12 (.var 1) (by simp [Open.callee]) hP.pool
  have hal : p.toNat % 128 = 0 := by rw [← hdi]; exact h.there.align
  obtain ⟨hpn, hwn, hap⟩ := h.poolN
  have hno : ∀ o, ¬ o ∈ KO.C.own := fun o ho ↦ by
    rw [show KO.C.own = [] from hP.own] at ho
    exact absurd ho List.not_mem_nil
  have hown : ∀ q, ¬ KO.In .own q := fun q ⟨_, ho, _⟩ ↦ hno _ ho
  have hK : KO.Ok := Open.ctx_ok_of (K := KO) h.rtO h.there hdi hsp rfl rfl hap (fun q hq ↦ (h.loc q hq).2) h.room
    (fun _ ho ↦ (hno _ ho).elim) (fun _ ho ↦ (hno _ ho).elim) fun q hq ↦ absurd hq (hown q)
  have hTb : 24 * T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hwn; omega
  have hMem : Open.Mem KO o.data.dmem := by
    refine Open.mem_of h.rtO h.live rfl hTb h.array.1 h.array.2 (fun q hq ↦ absurd hq (hown q)) h.stk h.top
  have hgen : Open.Bytes o.data.dmem p 8 KO.g0 := by
    have hw : WordAt o.data.dmem p 8 (wordOf o.data.dmem p 8) := ⟨fun i hi ↦ hMem.map .pool _ (inRange_ofNat (n := 640) (by omega) (by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r12 [] P.C) o.data :=
    Open.sat_open (K := KO) (pR := .r12) (ps := []) hMem h.rsp h.pool rfl hgen (fun _ ho ↦ by
      rw [show KO.C.rd = [] from hP.rd] at ho
      cases ho)
      (fun _ ho ↦ absurd ho List.not_mem_nil) h.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  have hKS : ∀ q, ¬ (waitCtx p (view P k S T p wp F σ.thr o.data)).Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hF16 : KO.F.toNat % 16 = 0 := by
    have h1 := h.pre.2.1
    have h2 := h.room
    rw [hsp, BitVec.toNat_sub] at h1
    show F.toNat % 16 = 0
    simp only [BitVec.toNat_ofNat] at h1
    omega
  have hopen := Open.quietOpen_view (K := KO) (σ := σ) (slot := (waitCtx p (view P k S T p wp F σ.thr o.data)).Slot) (priv := fun _ ↦ False) hfrag hK
    hP.check hP.fixed h.pc hSat rfl rfl h.budget hal hF16 (fun q ⟨_, ho, _⟩ ↦ by
      rw [show KO.C.rd = [] from hP.rd] at ho
      cases ho)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ by
      rw [show KO.C.wr = [] from hP.wr] at ho
      cases ho⟩) h.shut
  have hKok : (waitCtx p (view P k S T p wp F σ.thr o.data)).Ok := ⟨hpR, nofun, by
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
      · rw [show (openCtx P S T p wp F σ.thr o.data).C.wr = [] from hP.wr] at ho
        cases ho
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
      exact quiet_wait hP hp (Open.saved_of (K := KO.seen P.fin (Host.addrOf (k + P.ret)) o.data) (by
        show (reg (view P k S T p wp F σ.thr o.data) .rdi).toNat % 128 = 0
        rw [hdi]; exact hal) hvr.1 hvr.2.1) hKok hret
    stops := hStp
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun stk mem ↦ (h.bar _ hKS stk mem).setStop }

/-- `AtOpen.dispatchAtTo` with each stop entry as a stop. -/
theorem AtOpen.dispatchAt (h : AtOpen P k rt S T tbs off cell σ lines p wp F J o) (hP : P.Ok) (hp : Placed code k) :
    DispatchAt rt S T tbs off J cell σ lines wp o (view P k S T p wp F σ.thr o.data) (waitCtx p (view P k S T p wp F σ.thr o.data)).Slot
      (fun _ ↦ False) (Host.addrOf (k + P.out)) (JO P k S T p wp F σ.thr o.data)
      (Quiet.Inv (waitCtx p (view P k S T p wp F σ.thr o.data)) (k + P.ret) P.table) AtStop :=
  h.dispatchAtTo stopsOk_all hP hp

/-- At the end of the wait RSP and the pool's register are as at the opening. -/
theorem site_end (hP : P.Ok) (hp : Placed code k) {st : MachineState}
    (hI : Quiet.Inv (waitCtx p (view P k S T p wp F σ.thr o.data)) (k + P.ret) P.table st) (hpc : st.pc = Host.addrOf (k + P.out)) :
    reg st.data .rsp = F ∧ reg st.data .r12 = p ∧ st.data.df = false ∧ reg (view P k S T p wp F σ.thr o.data) .rdi = p := by
  have hvr := Open.viewRegs_get (K := openCtx P S T p wp F σ.thr o.data) (fin := P.fin) o.data.regs
  have hsp : rspOf (view P k S T p wp F σ.thr o.data) = F - 8#64 := hvr.2.1
  obtain ⟨e1, e2, e3⟩ := wait_out hP hp hI hpc
  have hpR : reg (view P k S T p wp F σ.thr o.data) .r12 = p := by
    refine (hvr.2.2 .r12 (by simp [Open.callee])).trans ?_
    unfold Open.Ctx.regV
    rw [hP.pool]
    rfl
  exact ⟨by rw [show reg st.data .rsp = _ from e1, hsp, BitVec.sub_add_cancel], e2.trans hpR, e3, hvr.1⟩

end

end

#guard_axioms AtOpen.dispatchAt
#guard_axioms site_end

end ProverX64V3Clmul.KeccakGkr.OpenSite
