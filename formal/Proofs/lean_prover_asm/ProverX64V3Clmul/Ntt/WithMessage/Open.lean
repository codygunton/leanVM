module

public import ProverX64V3Clmul.Ntt.WithMessage.Walks
public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Runtime.X64.NoStop
public meta import ProverAsm.Runtime.OpenCheck
public meta import ProverAsm.Runtime.QuietKit
import all ProverX64V3Clmul.Ntt.WithMessage.Walks
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s dispatch: its certificates

- `head`: the head's walk for the kit (`HeadCode`).
- The window from the opening (100, the store to `Pool::entry`) to `drain`'s call (112), with the wake loop (its cut is
  the read of a worker's flag, 207). The pool is in R14, and no slot of the frame is used.
- The wait, from the call's return (113) to 131: `Pool::entry` is closed, then `Pool::exited` is read until all that
  joined have left.
- `dispatchAt`: from the kit's facts at the opening (`OpenFacts`), the dispatch for the pool's contract.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.DeepPassWithMessage (code)

set_option Elab.async false

@[expose] public section

/-! ## The head and the lock -/

/-- The head's registers that the code after it uses: `IN_TASK`'s address and the number of tasks. -/
def headRs : List (Reg64 × Sym) := [(.rbp, itS), (.r15, nS)]

theorem head_ok : leafOk site headRs wHead.S2 = true ∧ leafOk site headRs wHead.S3 = true ∧
    leafOk site headRs wHead.S3 = true := by decide +kernel

/-- The head's walk. -/
def head [Kraken.Labels] : HeadCode code site headRs where
  jt := jtW
  cuts := [181, 72, 225, 230]
  sIT := 225
  sTopo := 230
  pool := 72
  cN := oneS
  cT := .cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2)
  s0 := wHead.S0
  s1 := wHead.S1
  s2 := wHead.S2
  s3 := wHead.S3
  s4 := wHead.S3
  wH := wHead
  cN_eval := fun h ↦ absurd h (by decide)
  cT_eval := fun env perf eff hp he ↦ by
    have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
        BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
      show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
      rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      simp
    show CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 2) = _
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide)]
  ok := head_ok
  okNt := fun _ h ↦ by cases h; rfl

/-- What the leaf at the opening has beside the kit's: `Pool::entry` is not written, and RBP is kept. -/
def openMore (lf : Leaf) : Bool := openRest lf && decide (lf.S.reg .rbp = some (.reg .rbp))

/-! ## The window -/

def openCert : Open.Cert := ⟨112, 207, [.rbx], [], [], [(".LDeepPassWithMessage_21", 196), (".LDeepPassWithMessage_23", 202),
  (".LDeepPassWithMessage_22", 206), (".LDeepPassWithMessage_24", 110), (".LDeepPassWithMessage_55", 262)]⟩

/-- At the read of worker `t + 1`'s flag. -/
def openHead : Open.St := Open.cutOf openCert code 60 100 (Open.openSt .r14 [] openCert)

/-- The callee-saved registers at `drain`'s call. -/
def openFin : Open.Vals := Open.finalsOf openCert code 60 [] openHead

/-! ## The wait -/

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop 113).take 19

/-- The registers of known value. -/
def waitKn : List (Reg64 × Nat) := [(.r12, 2 ^ 63)]

/-- The checker's states of the wait. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table .r14 [] waitCode 18 (Quiet.start waitKn)

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) := [(.rsp, .ini .rsp 0), (.r14, .ini .r14 0), (.rbp, .ini .rbp 0)]

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, .r14, []⟩

/-! ## The dispatch from its opening -/

/-- The site at the opening `o`, for the window's check: the pool `p`, the workers' array `wp`, the frame `F`, `S` bytes
of stack for the claims. -/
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

/-- **The sequential view of `drain`'s call** from the opening `o`: the generation one more, `Pool::entry` `0`, the call's
return address. -/
def view [Host] (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (openCtx S T p wp F thr o).view openFin (Host.addrOf (k + 113)) o

/-- The site's states between the opening and the call. -/
def JO [Host] (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((openCtx S T p wp F thr o).seen openFin (Host.addrOf (k + 113)) o) openFin code k openHead 60 r st

end

public section

theorem open_lock : ∃ lv, run code jtW (100 :: slow) 72 (lockS 304) = some lv ∧
    leavesOk (fun lf ↦ lockCore site headRs .r14 100 lf && openMore lf) lockBad lv = true := ⟨_, wOpen, by decide +kernel⟩

theorem open_check : Open.check openCert openFin code openHead 60 100 (Open.openSt .r14 [] openCert) = true := by decide +kernel

theorem open_fixed : openFin.fixed openCert = true := by decide +kernel

theorem open_pool : openFin.regs.lookup .r14 = some (.var 1) := by decide +kernel

theorem open_bit : openFin.regs.lookup .r12 = some (.lit 9223372036854775808) := by decide +kernel

theorem open_it : openFin.regs.lookup .rbp = some (.var 27) := by decide +kernel

theorem wait_check : Quiet.check .r14 [] waitCode 18 (Quiet.start waitKn) = true := by decide +kernel

/-- At `out` the wait is over, and those registers are as at the call. -/
theorem wait_regs : waitTable.all (fun x ↦ decide (x.1 ≤ 18) && (decide (x.1 ≠ 18) || (decide (x.2.ph = .waited) &&
    waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))) = true := by decide +kernel

theorem wait_last : Quiet.isInstr waitCode[18 - 1]? = true := by decide +kernel

section
variable [Host] {k : Nat} {p : BitVec 64} {m : MachineData}

/-- **The site meets `QuietWait`**: its call entered at `m` with the pool in R14 and the closing bit in R12; `J` its
states before the call. -/
theorem quiet (hp : Placed code k) {J : MachineState → Prop}
    (hJ : ∀ st₀, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
      ∀ g, calleeSaved g = true → st₀.data.regs.get64 g = m.regs.get64 g) (hK : (waitCtx p m).Ok)
    (hbit : m.regs.get64 .r12 = BitVec.ofNat 64 (2 ^ 63)) (hret : retOf m = Host.addrOf (k + 113)) :
    QuietWait Host.exe p (waitCtx p m).Slot m J (Host.addrOf (k + 131)) (Quiet.Inv (waitCtx p m) (k + 113) waitTable) := by
  refine Quiet.quietWait_of (K := waitCtx p m) (o := 18) (kn := waitKn) (Quiet.Frag.of_placed hp 113 19) hK hJ (fun r n h ↦ ?_) hret wait_check
  have e : waitKn.lookup r = if r = .r12 then some (2 ^ 63) else none := by cases r <;> rfl
  rw [e] at h
  split at h
  · rename_i hr
    cases h
    rw [hr]
    exact hbit
  · cases h

/-- **At `out`** the wait is over, and RSP, the pool's register and RBP are as the call left them. -/
theorem wait_out (hp : Placed code k) {st : MachineState} (h : Quiet.Inv (waitCtx p m) (k + 113) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 131)) :
    rspOf st.data = rspOf m + 8#64 ∧ reg st.data .r14 = reg m .r14 ∧ reg st.data .rbp = reg m .rbp ∧ st.data.df = false := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 18) (Quiet.Frag.of_placed hp 113 19) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y hy ↦ hs.regs y (Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  have h1 : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx p m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  have h2 : st.data.regs.get64 .r14 = Quiet.Ctx.ini (waitCtx p m) .r14 + BitVec.ofNat 64 0 := hreg (.r14, .ini .r14 0) (by simp [waitRegs])
  have h3 : st.data.regs.get64 .rbp = Quiet.Ctx.ini (waitCtx p m) .rbp + BitVec.ofNat 64 0 := hreg (.rbp, .ini .rbp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h1
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right nofun] at h2 h3
  exact ⟨h1, h2, h3, hs.df⟩

end

section
variable [Host] {k : Nat} {c : DispCtx} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {n S : Nat} {d0 : MachineData} {o : MachineState}

/-- The view's registers: the pool in RDI and R14, RSP 8 below the opening's, `IN_TASK`'s register kept. -/
theorem view_regs {T : Nat} {p wp F : BitVec 64} {thr : Nat → BitVec 64} {o : MachineData} :
    reg (view k S T p wp F thr o) .rdi = p ∧ rspOf (view k S T p wp F thr o) = F - 8#64 ∧ reg (view k S T p wp F thr o) .r14 = p ∧
      reg (view k S T p wp F thr o) .rbp = reg o .rbp ∧ retOf (view k S T p wp F thr o) = Host.addrOf (k + 113) ∧
      reg (view k S T p wp F thr o) .r12 = BitVec.ofNat 64 (2 ^ 63) := by
  have hvr := Open.viewRegs_get (K := openCtx S T p wp F thr o) (fin := openFin) o.regs
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v →
      reg (view k S T p wp F thr o) r = v.eval ((openCtx S T p wp F thr o).E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  exact ⟨hvr.1, hvr.2.1, hmr .r14 _ (by simp [Open.callee]) open_pool, hmr .rbp _ (by simp [Open.callee]) open_it, Open.view_ret,
    hmr .r12 _ (by simp [Open.callee]) open_bit⟩

/-- The view's memory: the opening's, but for the return address, the generation and `Pool::entry`. -/
theorem view_mem {T : Nat} {p wp base : BitVec 64} {thr : Nat → BitVec 64} {o : MachineData} :
    (view k S T p wp (base + 16#64) thr o).df = o.df ∧ Kept o.dmem (view k S T p wp (base + 16#64) thr o).dmem ∧
      SameOutside o.dmem (view k S T p wp (base + 16#64) thr o).dmem fun q ↦
        InRange base 16 q ∨ InRange p 8 q ∨ InRange (p + BitVec.ofNat 64 256) 8 q := by
  refine ⟨Open.view_df (K := openCtx S T p wp (base + 16#64) thr o) (fin := openFin) (ret := Host.addrOf (k + 113)) (d := o),
    fun q hq ↦ Open.view_kept hq, fun q hq ↦ Open.viewMem_off fun hs ↦ ?_⟩
  rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
  · exact absurd ho List.not_mem_nil
  · exact hq (.inr (.inr hs))
  · exact hq (.inr (.inl hs))
  · have hs : InRange (base + 16#64 - 8#64) 8 q := hs
    rw [show base + 16#64 - 8#64 = base + BitVec.ofNat 64 8 by bv_omega] at hs
    exact hq (.inl (BarFix.sub hs (by decide) (by decide)))

/-- **The site is a dispatch** for the pool's contract, from its opening to the end of its wait, for any set of stops
`Stp` that a dispatch may have. -/
theorem dispatchAt {Stp : MachineState → Prop} (hStp : StopsOk Stp) (hp : Placed code k) (hI : HeadInv site c σ lines d0)
    (hT : 2 ≤ c.X.T) (hw0 : c.X.w0 = 0) (hcell : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel) (hcells : CellsGot c.X.T c.X.tbs c.X.off)
    (htasks : CounterRoom c.X.T n 0) (hSd : S + drainFrame + 8 ≤ c.S) (hbud : c.rt.budget ≤ S + drainFrame)
    (hc : AtCore site k c .r14 100 n d0 o)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v)
    (OF : OpenFacts site c σ lines n S d0 o.data (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)) :
    DispatchAt c.rt S c.X.T c.X.tbs c.X.off (site.job c n) c.X.cell σ lines c.X.wp o (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)
      (waitCtx c.X.p (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)).Slot (fun _ ↦ False) (Host.addrOf (k + 131))
      (JO k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)
      (Quiet.Inv (waitCtx c.X.p (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)) (k + 113) waitTable) Stp := by
  have PP := hI.pool hT
  have hf := hI.fr
  have hf1 := hf.lo; have hf2 := hf.top; have hf3 := hf.S8
  have hf4 : site.fsz = 304 := rfl
  have hpn := (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
  have hwn := (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2
  have hF : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  let KO := openCtx S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data
  obtain ⟨hdi, hsp, hpR, -, hret, h12⟩ := view_regs (k := k) (S := S) (T := c.X.T) (p := c.X.p) (wp := c.X.wp) (F := c.base + 16#64) (thr := σ.thr)
    (o := o.data)
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) o.data.regs
  have hal : c.X.p.toNat % 128 = 0 := by rw [← hdi]; exact OF.there.align
  have hown : ∀ q, ¬ KO.In .own q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hroom : S + drainFrame + 8 ≤ (c.base + 16#64).toNat := by omega
  have hK : KO.Ok := Open.ctx_ok_of (K := KO) OF.rtO OF.there hdi hsp rfl rfl PP.workers (fun q hq ↦ (OF.loc q hq).2) hroom
    (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil) fun q hq ↦ absurd hq (hown q)
  have hTb : 24 * c.X.T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hwn; omega
  have hMem : Open.Mem KO o.data.dmem := by
    refine Open.mem_of OF.rtO OF.live rfl hTb OF.array.1 OF.array.2 (fun q hq ↦ absurd hq (hown q)) OF.stk OF.top
  have hgen : Open.Bytes o.data.dmem c.X.p 8 KO.g0 := by
    have hw : WordAt o.data.dmem c.X.p 8 (wordOf o.data.dmem c.X.p 8) := ⟨fun i hi ↦ hMem.map .pool _ (inRange_ofNat (n := 640) (by omega) (by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r14 [] openCert) o.data :=
    Open.sat_open (K := KO) (pR := .r14) (ps := []) hMem hc.rsp hc.pool rfl hgen (fun _ ho ↦ absurd ho List.not_mem_nil)
      (fun _ ho ↦ absurd ho List.not_mem_nil) hc.df
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  have hKS : ∀ q, ¬ (waitCtx c.X.p (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)).Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hF16 : KO.F.toNat % 16 = 0 := by
    have := hf.al
    show (c.base + 16#64).toNat % 16 = 0
    omega
  have hopen := Open.quietOpen_view (K := KO) (σ := σ) (slot := (waitCtx c.X.p (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)).Slot)
    (priv := fun _ ↦ False) hfrag hK open_check open_fixed hc.pc hSat rfl rfl hbud hal hF16 (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) hshut
  have hKok : (waitCtx c.X.p (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data)).Ok := ⟨hpR, nofun, by
    show c.X.p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpn
    unfold poolExited
    omega, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil, fun _ ho ↦ absurd ho List.not_mem_nil⟩
  have hexit := OF.memV.exited
  exact {
    pre := by have := OF.pre; rwa [hw0] at this
    cellEq := hcell
    rtAt := OF.rtV
    tls := OF.tls
    cells := hcells
    loc := fun q hq ↦ (OF.loc q hq).1
    there := OF.there
    room := htasks
    entry0 := by rw [hdi]; exact (Open.view_entry hK).wordAt (by decide)
    exited0 := by rw [hdi]; exact hexit
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hdi]
      exact quiet hp (Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 113)) o.data) (by
        show (reg (view k S c.X.T c.X.p c.X.wp (c.base + 16#64) σ.thr o.data) .rdi).toNat % 128 = 0
        rw [hdi]; exact hal) hvr.1 hvr.2.1) hKok h12 hret
    stops := hStp
    slots := fun _ _ q hq ↦ hq.elim (fun h ↦ (hKS q h).elim) False.elim
    pool := fun stk mem ↦ OF.bar _ hKS Stp stk mem }

end

end

#guard_axioms open_check
#guard_axioms wait_out
#guard_axioms dispatchAt

end ProverX64V3Clmul.Ntt.WithMessage
