module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Env
public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Pick
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: the start of a task (x86-64)

`TaskSt`: at the head of the task `t` (61). `tdiv_go`: from there past the division by the segment's number of tasks (81), the task's segment and its number there computed.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- The locals' words that the whole task loop keeps. -/
def lLoop (x : Cx) (a : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, a), (128, x.E.fold), (152, BitVec.ofNat 64 (4800 * x.M.group)), (160, BitVec.ofNat 64 x.c.stop), (184, sumsAddr x.L x.c.worker), (192, x.E.tasksP)]

/-- **At the head of the task `t`**, the sums `v`. -/
structure TaskSt [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  body : Body x a (lLoop x a) v t m.dmem
  rbp : reg m .rbp = x.E.fold
  r13 : reg m .r13 = BitVec.ofNat 64 x.c.stop
  r14 : reg m .r14 = BitVec.ofNat 64 (4800 * x.M.group)
  r15 : reg m .r15 = BitVec.ofNat 64 t

/-- With the task divided: its segment in RAX, its group's number in RSI. -/
structure TaskDiv [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends TaskSt x a v t m where
  rax : reg m .rax = BitVec.ofNat 64 (x.M.seg t)
  rsi : reg m .rsi = BitVec.ofNat 64 (t % x.M.tasks)

end

sym_walk w61 := run code jt cuts 61 s61
sym_walk w73 := run code jt cuts 73 frS
sym_walk w80 := run code jt cuts 80 frS

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

omit [Host] in
theorem TaskSt.keep [Kraken.Labels] (hx : FOk x P W T slots dst) (ht : t < x.c.stop) {m m' : MachineData} (h : TaskSt x a v t m) (h1 : rspOf m' = rspOf m) (h2 : m'.df = m.df)
    (h3 : ∀ q, m'.dmem.get? q = m.dmem.get? q) (h4 : ∀ r ∈ [Reg64.rbp, .r13, .r14, .r15], reg m' r = reg m r) : TaskSt x a v t m' :=
  ⟨h1.trans h.rsp, h2.trans h.df, h.body.same hx.toOk (Nat.le_of_lt ht) h3, (h4 _ (by simp)).trans h.rbp, (h4 _ (by simp)).trans h.r13, (h4 _ (by simp)).trans h.r14,
    (h4 _ (by simp)).trans h.r15⟩

/-- **The task's division.** -/
theorem tdiv_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 61))
    (h : TaskSt x a v t st.data) : Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 81) ∧ TaskDiv x a v t s.data) st := by
  obtain ⟨-, -, -, -, -, n1, n2, -, n3⟩ := hx.toOk.task ht
  have hlt : t < 2 ^ 64 := by have := hx.toOk.task_lt ht; omega
  obtain ⟨R1, e1⟩ := hx.toOk.tasksR (some a)
  obtain ⟨w1, -⟩ := e1 _ _ h.body.mem
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (x.E.tasksP, 8)] [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.tasksP, 8)]) ⟨hx.toOk.locR, R1, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (x.E.tasksP, 8)] [1] 0) s61 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, trivial⟩ trivial trivial
    ⟨(h.body.mem.load (v := x.E.tasksP) (by simp [lLoop])).trans (ptr0 _).symm, trivial⟩
  have e15 : ((Sym.reg .r15).eval (wenv st.data [(x.B, x.F), (x.E.tasksP, 8)] [1] 0)).toNat = t := (congrArg _ h.r15).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hlt))
  have eT : ((Sym.load 1 0 8).eval (wenv st.data [(x.B, x.F), (x.E.tasksP, 8)] [1] 0)).toNat = x.M.tasks := loadN rfl w1
  have vT : (Sym.load 1 0 8).eval (wenv st.data [(x.B, x.F), (x.E.tasksP, 8)] [1] 0) = BitVec.ofNat 64 x.M.tasks := ld (b := x.E.tasksP) rfl w1
  have keep : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, x.F), (x.E.tasksP, 8)] [1] 0) S s.data → writesWithin S [] = true → stays S [.rbp, .r13, .r14, .r15] = true →
      S.reg .rsp = some (.ptr 0 8) → TaskSt x a v t s.data := fun h1 h2 h3 h4 ↦ h.keep hx ht ((h1.regs .rsp _ h4).trans h.rsp.symm) h1.df (quiet W1.wf h1 h2) (stays_at h1 h3)
  -- the move of the remainder to RSI
  have fin : ∀ {s : MachineState} {i : Nat} {S : SState} {y : Sym}, TaskSt x a v t s.data → reg s.data .rax = BitVec.ofNat 64 (t / x.M.tasks) →
      run code jt cuts i frS = some [⟨[], S, .at 81⟩] → s.pc = Host.addrOf (k + i) → writesWithin S [] = true → stays S [.rbp, .r13, .r14, .r15, .rax] = true → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rsi = some y → y.eval (wenv s.data [(x.B, x.F)] [] 0) = BitVec.ofNat 64 (t % x.M.tasks) →
      Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 81) ∧ TaskDiv x a v t s.data) s := fun {s i S y} hs hax hw hpc' h1 h2 h3 h4 h5 ↦ by
    have W2 : Win (x.rd bs) (x.wr bs) s.data.dmem [(x.B, x.F)] [] := hs.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
    refine W2.walk hx.toOk.lift hp hw (ret := 0) hpc' (frM hx hs.rsp) (by ats) ⟨fun s' ⟨g1, _, g3⟩ ↦ .done _ ⟨g3, ?_, ?_, (g1.regs .rsi _ h4).trans h5⟩, trivial⟩
    · exact hs.keep hx ht ((g1.regs .rsp _ h3).trans hs.rsp.symm) g1.df (quiet W2.wf g1 h1) fun r hr ↦ stays_at g1 h2 r (show r ∈ [Reg64.rbp, .r13, .r14, .r15] ++ [Reg64.rax] from List.mem_append_left _ hr)
    · exact (stays_at g1 h2 .rax (by simp)).trans hax
  have post : ∀ {s s' : MachineState}, TaskSt x a v t s.data → (∀ r, r ≠ .rax → r ≠ .rdx → reg s'.data r = reg s.data r) → (∀ q, s'.data.dmem.get? q = s.data.dmem.get? q) →
      s'.data.df = s.data.df → TaskSt x a v t s'.data := fun hs e1 e2 e3 ↦ hs.keep hx ht (e1 .rsp (by decide) (by decide)) e3 e2 fun r hr ↦
        e1 r (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)
  refine W1.walk hx.toOk.lift hp w61 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, fun s ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · ev [eT] at c1
    omega
  · ev [eT, e15] at c1
    have hs := keep h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hax : reg s.data .rax = BitVec.ofNat 64 t := (h1.regs .rax (.un .trunc .W32 (.reg .r15)) (by decide +kernel)).trans (BitVec.eq_of_toNat_eq (by
      rw [tn_trunc, e15, BitVec.toNat_ofNat]; omega))
    refine (div_go hp (.inl rfl) (by decide +kernel) h3 hax ((h1.regs .rcx (.load 1 0 8) (by decide +kernel)).trans vT) (h1.regs .rdx (.lit 0) (by decide +kernel)) hlt n3 n1
      fun _ ↦ ⟨c1.1.1, c1.1.2⟩).bindR fun s' ⟨p1, e1, e2, e3, e4, e5⟩ ↦ fin (post hs e3 e4 e5) e1 w80 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (y := .un .trunc .W32 (.reg .rdx)) (by decide +kernel) ?_
    refine BitVec.eq_of_toNat_eq ?_
    have : ((Sym.reg .rdx).eval (wenv s'.data [(x.B, x.F)] [] 0)).toNat = t % x.M.tasks := (congrArg _ e2).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt)))
    have hm : t % x.M.tasks < x.M.tasks := Nat.mod_lt _ n1
    rw [tn_trunc, this, BitVec.toNat_ofNat]
    omega
  · have hs := keep h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (div_go hp (.inr rfl) (by decide +kernel) h3 ((h1.regs .rax (.reg .r15) (by decide +kernel)).trans h.r15) ((h1.regs .rcx (.load 1 0 8) (by decide +kernel)).trans vT)
      (h1.regs .rdx (.lit 0) (by decide +kernel)) hlt n3 n1 fun h ↦ absurd h (by decide)).bindR fun s' ⟨p1, e1, e2, e3, e4, e5⟩ ↦
        fin (post hs e3 e4 e5) e1 w73 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (y := .reg .rdx) (by decide +kernel) e2

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
