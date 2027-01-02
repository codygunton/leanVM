module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Copy
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
public meta import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: the tasks of a claim, and its return (x86-64)

`task_go`: one task, from its head (61) to the next one's, or past the last (1059). `tasks_go`: all of them, so the sums have each task's quad, in order, and the table each task's rows.
`ret_go`: the epilogue.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (AddSpecIn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- **Past the last task** (1059): the sums `v`, all of the claim's rows in the table. -/
structure DoneSt [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (m : MachineData) : Prop where
  rsp : rspOf m = x.B + 8#64
  df : m.df = false
  body : Body x a [] v x.c.stop m.dmem

end

sym_walk w57 := run code jt cuts 57 frS
sym_walk w1059 := run code jt cuts 1059 s1059

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

/-- **The end of a task**: to the next one's head, or past the last. -/
theorem next_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 57))
    (h : CopySt x W T a v t (38400 * x.M.n t) (t + 1) st.data) :
    Eventually (x.tr bs) (fun s ↦ t + 1 < x.c.stop ∧ s.pc = Host.addrOf (k + 61) ∧ TaskSt x a v (t + 1) s.data ∨
      t + 1 = x.c.stop ∧ s.pc = Host.addrOf (k + 1059) ∧ DoneSt x a v s.data) st := by
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F)] [] := h.mem.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.rsp
  have hs : x.c.stop < 2 ^ 64 := by have := hx.le; have := (hx.toOk.task ht).2.2.2.2.2.2.1; omega
  have e15 : ((Sym.reg .r15).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = t + 1 := (congrArg _ h.r15).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have e13 : ((Sym.reg .r13).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = x.c.stop := (congrArg _ h.r13).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hs))
  have R := h.mem.rows hx.toOk ht0 ht
  have body : ∀ {l' : List (Nat × BitVec 64)} {d : DataMem}, (∀ w ∈ l', w ∈ lTask x W T a t) → (∀ q, d.get? q = st.data.dmem.get? q) → Body x a l' v (t + 1) d := fun hl q ↦
    (show Body x a _ v (t + 1) st.data.dmem from ⟨h.mem.body.mem.sub hl, h.mem.body.slot, R⟩).same hx.toOk (Nat.succ_le_of_lt ht) q
  refine W1.walk hx.toOk.lift hp w57 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ .done _ (.inr ?_), fun s ⟨h1, cc, h3⟩ ↦ .done _ (.inl ?_), trivial⟩
  all_goals
    ev [e13, e15] at cc
    have q := quiet W1.wf h1 (by decide +kernel)
  · have B := body (l' := []) (fun _ h ↦ absurd h List.not_mem_nil) q
    rw [cc] at B
    exact ⟨cc, h3, (h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df, B⟩
  · have keep := stays_at h1 (L := [.r13, .r14, .r15]) (by decide +kernel)
    exact ⟨by omega, h3, (h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rfl, h1.df.trans h.df, body (l' := lLoop x a) (by simp [lLoop, lTask]) q,
      (h1.regs .rbp (.load 0 128 8) (by decide +kernel)).trans (h.mem.body.mem.load (by simp [lTask])), (keep _ (by simp)).trans h.r13, (keep _ (by simp)).trans h.r14,
      (keep _ (by simp)).trans h.r15⟩

/-- **A task's rows into the table**, and on to the next task. -/
theorem put_go (hx : FOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 978))
    (h : QuadSt x P W T a v t st.data) (h12 : reg st.data .r12 = BitVec.ofNat 64 (x.M.seg t)) (hbx : reg st.data .rbx = BitVec.ofNat 64 (t % x.M.tasks)) :
    Eventually (x.tr bs) (fun s ↦ t + 1 < x.c.stop ∧ s.pc = Host.addrOf (k + 61) ∧ TaskSt x a v (t + 1) s.data ∨
      t + 1 = x.c.stop ∧ s.pc = Host.addrOf (k + 1059) ∧ DoneSt x a v s.data) st := by
  refine (first_go hx hb hp ht0 ht hpc h h12 hbx).bindR fun s1 h1 ↦ ?_
  refine (mid_go hx hb hp ht0 ht h1.1 h1.2).bindR fun s2 h2 ↦ ?_
  refine (last_go hx hb hp ht0 ht h2.1 h2.2.1 h2.2.2).bindR fun s3 h3 ↦ ?_
  exact next_go hx hb hp ht0 ht h3.1 h3.2

/-- **One task**, from its head. -/
theorem task_go (hx : FOk x P W T slots dst) (hadd : AddSpecIn x.S') (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 61)) (h : TaskSt x a v t st.data) :
    Eventually (x.tr bs) (fun s ↦ t + 1 < x.c.stop ∧ s.pc = Host.addrOf (k + 61) ∧ TaskSt x a (taskSums x.M v t) (t + 1) s.data ∨
      t + 1 = x.c.stop ∧ s.pc = Host.addrOf (k + 1059) ∧ DoneSt x a (taskSums x.M v t) s.data) st := by
  refine (write_go hx hb hp ht hpc h).bindR fun s1 h1 ↦ ?_
  refine (quad_go hx hb hp ht h1.1 h1.2.1 h1.2.2.1 h1.2.2.2).bindR fun s2 h2 ↦ ?_
  generalize hv : taskSums x.M v t = v'
  refine (weight_go hx hv.symm hadd hb hp ht h2.1 h2.2).bindR fun s3 h3 ↦ ?_
  exact put_go hx hb hp ht0 ht h3.1 h3.2.toQuadSt h3.2.r12 h3.2.rbx

omit [Host] in
theorem foldl_one {α : Type} (f : α → ℕ → α) (v : α) (t : ℕ) : (List.range' t (0 + 1)).foldl f v = f v t := rfl

omit [Host] in
theorem foldl_more {α : Type} (f : α → ℕ → α) (v : α) (t n : ℕ) : (List.range' t (n + 1 + 1)).foldl f v = (List.range' (t + 1) (n + 1)).foldl f (f v t) := rfl

/-- **All tasks of the claim.** -/
theorem tasks_go (hx : FOk x P W T slots dst) (hadd : AddSpecIn x.S') (hb : Buf x bs a) (hp : Placed code k) : ∀ (n t : Nat) (v : Fin 8 → ℕ → ℕ), t + (n + 1) = x.c.stop → x.c.start ≤ t →
    ∀ {st : MachineState}, st.pc = Host.addrOf (k + 61) → TaskSt x a v t st.data →
      Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 1059) ∧ DoneSt x a ((List.range' t (n + 1)).foldl (taskSums x.M) v) s.data) st
  | 0, t, v, hn, h0, _, hpc, h => by
    rw [foldl_one]
    refine (task_go hx hadd hb hp h0 (by omega) hpc h).monoR fun s hs ↦ ?_
    rcases hs with ⟨hs, -⟩ | ⟨-, hs⟩
    · omega
    · exact hs
  | n + 1, t, v, hn, h0, _, hpc, h => by
    rw [foldl_more]
    refine (task_go hx hadd hb hp h0 (by omega) hpc h).bindR fun s hs ↦ ?_
    rcases hs with ⟨-, p, hs⟩ | ⟨hs, -⟩
    · exact tasks_go hx hadd hb hp n (t + 1) _ (by omega) (by omega) p hs
    · omega

/-- **The epilogue**: the claim returns. -/
theorem ret_go (hx : FOk x P W T slots dst) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1059)) (h : DoneSt x a v st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Int64.ofBitVec (x.savW 6) ∧ rspOf s.data = rspOf x.m0 + 8#64 ∧ (∀ g, calleeSaved g = true → s.data.regs.get64 g = x.m0.regs.get64 g) ∧
      s.data.df = false ∧ ∀ q, s.data.dmem.get? q = st.data.dmem.get? q) st := by
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.V, 56)] [0] := by
    refine ⟨fun r hr ↦ ?_, fun i r hi ↦ .inl ?_⟩
    · obtain rfl := List.mem_singleton.1 hr
      have hs : ∀ i < 56, InRange x.V 56 (x.V + BitVec.ofNat 64 i) := fun i hi ↦ LibcWitness.inRange_ofNat hi (by decide)
      exact ⟨fun i hi ↦ h.body.mem.map .sav _ (hs i hi), hx.toOk.sav_nw, fun i hi ↦ .inr (.inr (.inl (hx.toOk.sav_stk (hs i hi))))⟩
    · have := (List.getElem?_eq_some_iff.1 hi).1
      have : i = 0 := by simpa using this
      rw [this]; exact List.mem_singleton_self _
  have hB : x.B + 8#64 = x.V + BitVec.ofInt 64 (-1464) := by
    rw [hx.hB]; unfold Cx.V
    bv_omega
  have hm : Match (wenv st.data [(x.V, 56)] [0] 0) s1059 st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨h.rsp.trans hB, trivial⟩ trivial trivial trivial
  have l : ∀ i < 7, (Sym.load 0 (8 * i) 8).eval (wenv st.data [(x.V, 56)] [0] 0) = x.savW i := fun i hi ↦
    ldW (env := wenv st.data [(x.V, 56)] [0] 0) (r := 0) (b := x.V) rfl (h.body.mem.sav i hi)
  refine W1.walk hx.toOk.lift hp w1059 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨h3.trans (congrArg _ (l 6 (by decide))), ?_, fun g hg ↦ ?_, h1.df.trans h.df,
    quiet W1.wf h1 (by decide +kernel)⟩, trivial⟩
  · refine (h1.regs .rsp (.ptr 0 56) (by decide +kernel)).trans ?_
    show x.V + BitVec.ofInt 64 56 = _
    unfold Cx.V
    bv_omega
  · cases g <;> cases hg
    · exact (h1.regs .rbx (.load 0 0 8) (by decide +kernel)).trans (l 0 (by decide))
    · exact (h1.regs .rbp (.load 0 40 8) (by decide +kernel)).trans (l 5 (by decide))
    · exact (h1.regs .r12 (.load 0 8 8) (by decide +kernel)).trans (l 1 (by decide))
    · exact (h1.regs .r13 (.load 0 16 8) (by decide +kernel)).trans (l 2 (by decide))
    · exact (h1.regs .r14 (.load 0 24 8) (by decide +kernel)).trans (l 3 (by decide))
    · exact (h1.regs .r15 (.load 0 32 8) (by decide +kernel)).trans (l 4 (by decide))

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
