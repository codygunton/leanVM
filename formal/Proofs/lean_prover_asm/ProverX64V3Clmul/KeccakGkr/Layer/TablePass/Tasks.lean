module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.End
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Copy
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: the tasks of a claim, and its return (x86-64)

`task_go`: one task, from its head (64) to the next one's, or past the last (723). `tasks_go`: all of them, so the sums have each task's quad, in order, and the table each task's rows.
`ret_go`: the epilogue.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (AddSpecIn)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte stored)

@[expose] public section

/-- **Past the last task** (723): the sums `v`, all of the claim's rows in the table. -/
structure DoneSt [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (m : MachineData) : Prop where
  rbp : reg m .rbp = Cx.fp x
  df : m.df = false
  body : Body x a [] v x.c.stop m.dmem

end

sym_walk w59 := run code claimJt cuts 59 frS
sym_walk w723 := run code claimJt cuts 723 s723

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t : Nat}

/-- **The end of a task**: to the next one's head, or past the last. -/
theorem next_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 59))
    (h : CopySt x T a v t (38400 * x.M.n t) (t + 1) st.data) :
    Eventually (x.tr bs) (fun s ↦ t + 1 < x.c.stop ∧ s.pc = Host.addrOf (k + 64) ∧ TaskSt x a v (t + 1) s.data ∨
      t + 1 = x.c.stop ∧ s.pc = Host.addrOf (k + 723) ∧ DoneSt x a v s.data) st := by
  have hF := hx.hF
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F)] [] := h.mem.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F)]) ⟨hx.toOk.locR, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F)] [] 0) frS st.data := frM hx h.rsp
  have hs : x.c.stop < 2 ^ 64 := by have := hx.le; have := (hx.toOk.task ht).2.2.2.2.2.2.1; omega
  have e14 : ((Sym.reg .r14).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = t + 1 := (congrArg _ h.r14).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega)))
  have e48 : ((Sym.load 0 48 8).eval (wenv st.data [(x.B, x.F)] [] 0)).toNat = x.c.stop := h.mem.body.mem.loadN (by simp [lBlk, lLoop]) hs
  have B0 : Body x a (lBlk x T a t) v (t + 1) st.data.dmem := ⟨h.mem.body.mem, h.mem.body.slot, h.mem.rows hx.toOk ht0 ht⟩
  have key : ∀ {S : SState} {s : MachineState}, Match (wenv st.data [(x.B, x.F)] [] 0) S s.data → writesWithin S [(0, 32, 40)] = true → bodyOk S [] = true → wrote8 S 0 32 = true →
      wroteS S 0 32 = .reg .r14 → At x a (lLoop x a (t + 1)) v (t + 1) s.data := fun {S s} h1 c1 c2 c3 c4 ↦ by
    obtain ⟨m1, -⟩ := B0.walk hx.toOk hb (Nat.succ_le_of_lt ht) (l' := (lLoop x a t).tail) (rs := []) ⟨hx.toOk.locR, trivial⟩ W1.wf h1 (lim := [(0, 32, 40)]) c1 (by rw [hF]; rfl)
      (fun _ h ↦ List.mem_append_right _ (List.mem_of_mem_tail h)) (by rw [hF]; simp [lLoop]) (fun κ hκ ↦ by rw [hF]; cases κ <;> first | rfl | exact absurd rfl hκ)
    obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 c2
    have w : WordAt s.data.dmem (x.B + BitVec.ofNat 64 32) 8 (BitVec.ofNat 64 (t + 1)).toNat :=
      stored h1 (r := 0) (b := x.B) (n := x.F) rfl (by omega) (wrote8_at c3) (by rw [c4]; exact h.r14)
    exact ⟨(h1.regs .rsp _ (of_decide_eq_true b1)).trans rfl, h1.df.trans h.df, (stays_at h1 b2 .rbp (by simp)).trans h.rbp, m1.mem.cons w, m1.slot, m1.tab⟩
  refine W1.walk hx.toOk.lift hp w59 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, cc, h3⟩ ↦ .done _ (.inr ?_), fun s ⟨h1, cc, h3⟩ ↦ .done _ (.inl ?_), trivial⟩
  all_goals
    ev [e14, e48] at cc
    have A := key h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [cc] at A
    exact ⟨cc, h3, A.rbp, A.df, A.body.mem.sub fun _ h ↦ absurd h List.not_mem_nil, A.body.slot, A.body.tab⟩
  · exact ⟨by omega, h3, A, (h1.regs .rbx (.load 0 40 8) (by decide +kernel)).trans (h.mem.body.mem.load (by simp [lBlk, lLoop]))⟩

/-- **One task**, from its head. -/
theorem task_go (hx : TOk x P W T slots dst) (hadd : AddSpecIn x.S') (hb : Buf x bs a) (hp : Placed code k) (ht0 : x.c.start ≤ t) (ht : t < x.c.stop) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 64)) (h : TaskSt x a v t st.data) :
    Eventually (x.tr bs) (fun s ↦ t + 1 < x.c.stop ∧ s.pc = Host.addrOf (k + 64) ∧ TaskSt x a (taskSums x.M v t) (t + 1) s.data ∨
      t + 1 = x.c.stop ∧ s.pc = Host.addrOf (k + 723) ∧ DoneSt x a (taskSums x.M v t) s.data) st := by
  refine (tdiv_go hx hb hp ht hpc h).bindR fun _ ⟨p1, h1⟩ ↦ (start_go hx hb hp ht p1 h1).bindR fun _ ⟨p2, h2⟩ ↦ ?_
  refine (blocks_go hx hb hp ht (x.M.n t / 2 - 1) 0 (by rcases (hx.task ht).1 with e | e <;> rw [e]) p2 h2).bindR fun _ ⟨p3, h3⟩ ↦ (quad_go hx hb hp ht p3 h3).bindR fun _ ⟨p4, h4⟩ ↦ ?_
  generalize hv : taskSums x.M v t = v'
  refine (weight_go hx hv.symm hadd hb hp ht p4 h4).bindR fun _ ⟨p5, h5⟩ ↦ (first_go hx hb hp ht0 ht p5 h5).bindR fun _ ⟨p6, h6⟩ ↦ ?_
  exact (mid_go hx hb hp ht0 ht p6 h6).bindR fun _ ⟨p7, h7, r7⟩ ↦ (last_go hx hb hp ht0 ht p7 h7 r7).bindR fun _ ⟨p8, h8⟩ ↦ next_go hx hb hp ht0 ht p8 h8

/-- **All tasks of the claim.** -/
theorem tasks_go (hx : TOk x P W T slots dst) (hadd : AddSpecIn x.S') (hb : Buf x bs a) (hp : Placed code k) : ∀ (n t : Nat) (v : Fin 8 → ℕ → ℕ), t + (n + 1) = x.c.stop → x.c.start ≤ t →
    ∀ {st : MachineState}, st.pc = Host.addrOf (k + 64) → TaskSt x a v t st.data →
      Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 723) ∧ DoneSt x a ((List.range' t (n + 1)).foldl (taskSums x.M) v) s.data) st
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
theorem ret_go (hx : TOk x P W T slots dst) (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 723)) (h : DoneSt x a v st.data) :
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
  have hm : Match (wenv st.data [(x.V, 56)] [0] 0) s723 st.data := match_ofMachine_ro ⟨rfl, trivial⟩ ⟨h.rbp, trivial⟩ trivial trivial trivial
  have l : ∀ i < 7, (Sym.load 0 (8 * i) 8).eval (wenv st.data [(x.V, 56)] [0] 0) = x.savW i := fun i hi ↦
    ldW (env := wenv st.data [(x.V, 56)] [0] 0) (r := 0) (b := x.V) rfl (h.body.mem.sav i hi)
  refine W1.walk hx.toOk.lift hp w723 (ret := 0) hpc hm (by ats) ⟨fun s ⟨h1, _, h3⟩ ↦ .done _ ⟨h3.trans (congrArg _ (l 6 (by decide))), ?_, fun g hg ↦ ?_, h1.df.trans h.df,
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

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
