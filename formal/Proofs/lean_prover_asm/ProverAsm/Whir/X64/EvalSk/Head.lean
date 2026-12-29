module

public import ProverAsm.Whir.X64.EvalSk.State
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.EvalSk.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirInduceEvalSkAtVks

/-!
# `eval_sk_at_vks`: the two allocations

From the entry to `malloc(8 N + 8)` (`entry_step`), its null check and `log_n = 0` (`a1_step`), `memset` (`b2_step`),
`malloc(8 N)` (`a2_step`), its null check and the way into the fill (`a3_step`).
-/

namespace ProverAsm.Whir.X64.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Whir.X64.HeapFn
open ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wA1 := run code (jumpTable code) cuts a1.i a1.S

sym_walk wB2 := run code (jumpTable code) cuts b2.i b2.S

sym_walk wA2 := run code (jumpTable code) cuts a2.i a2.S

sym_walk wA3 := run code (jumpTable code) cuts a3.i a3.S

end

public section

/-! ## Words -/

section
variable {env : Env} [Kraken.Labels] {N : Nat}

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem and64_self (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem ev_szS (h : (env.vars 4).toNat = N) (hN : N < 64) : (szS.eval env).toNat = 8 * N + 8 := by
  simp [szS, Sym.eval, BinOp.apply, low, ext, BitVec.toNat_add, BitVec.toNat_mul, h]
  omega

theorem ev_n8 (h : (env.vars 4).toNat = N) (hN : N < 64) :
    (Sym.bin .mul .W64 (.var 4) (.lit 8)).eval env = BitVec.ofNat 64 (8 * N) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, BinOp.apply, low, ext, BitVec.toNat_mul, h]
  omega

/-- A test of a register against itself. -/
theorem ev_test (j : Nat) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = (env.vars j == 0#64) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N : Nat} {σ0 : RtState} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

theorem std_a1 : Std a1 = true := by decide +kernel
theorem std_b1 : Std b1 = true := by decide +kernel
theorem std_b2 : Std b2 = true := by decide +kernel
theorem std_a2 : Std a2 = true := by decide +kernel
theorem std_a3 : Std a3 = true := by decide +kernel
theorem std_v16 : Std v16 = true := by decide +kernel
theorem std_e4 : Std e4 = true := by decide +kernel
theorem std_v4 : Std v4 = true := by decide +kernel
theorem std_f1 : Std f1 = true := by decide +kernel
theorem std_lw : Std lw = true := by decide +kernel
theorem std_ph : Std ph = true := by decide +kernel
theorem std_pe : Std pe = true := by decide +kernel
theorem std_ps : Std ps = true := by decide +kernel

/-- The bounds a cut asks, after an edge. -/
theorem bd_edge (hpre : EvalSkPre rt S σ0 N m0) {c B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtS k m0 σ0 S c P g st) (hc : Std c = true) (hB : Std B = true) (hb : B.bounds = alignB)
    {σg : List (Nat × Sym)} (hσ : σg.all (fun q => decide (30 ≤ q.1)) = true) (d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σg (c.envAt k g st.data)) d)).toNat < q.2 :=
  alignB_ok hpre ((gb_of hA hc).sub fun _ hj => gOf_low hσ hj _) hB hb d

/-- The bounds a cut asks, after a call. -/
theorem bd_call (hpre : EvalSkPre rt S σ0 N m0) {c B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtS k m0 σ0 S c P g st) (hc : Std c = true) (hB : Std B = true) (hb : B.bounds = alignB)
    {σg : List (Nat × Sym)} {res : List (Reg64 × Nat)} (hσ : σg.all (fun q => decide (30 ≤ q.1)) = true)
    (hr : res.all (fun q => decide (30 ≤ q.2)) = true) (d' d : MachineData) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σg res [] (c.envAt k g st.data) d') d)).toNat < q.2 :=
  alignB_ok hpre ((gb_of hA hc).sub fun _ hj => gC_low hσ hr hj _) hB hb d

/-- **From the entry to the first `malloc`'s return.** -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : EvalSkPre rt S σ0 N m0) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtS k m0 σ0 S a1 (PA1 rt σ0 m0 N) g' st') ⟨m0, Host.addrOf k⟩ := by
  have hS : 64 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS
  have hN := hpre.2.2.2.2.1
  have h4 := n_ghost hpre hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hrun := hA.p.leaf hA hm (lim := [(0, 0, 64)]) (by decide +kernel)
    fun a h => wr_frame hpre hS hA entry_std hA.p.rt h
  have hrdi : (reg st1.data .rdi).toNat = 8 * N + 8 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi szS rfl]
    exact ev_szS h4 hN
  refine call_malloc hpre.1 hSr hmal hA hm hpc hrun (call_rsp hA entry_std hm rfl) hrdi (by omega)
    (fun r b n h => (regk_std hpre hS (gb_of hA entry_std) entry_std rfl h).2) (B := a1) rfl (σg := [])
    (res := [(.rax, 30)]) (p := 14) (lim := [(0, 0, 64)]) (by decide +kernel) (by decide) rfl
    (fun d => bd_call hpre hA entry_std std_a1 rfl rfl rfl d d) (fun d => cov_frame entry_std std_a1 rfl)
    fun d σ' hr _ hcase => ⟨σ', hr, ?_⟩
  rcases hcase with ⟨h, -⟩ | ⟨h0, hb, ha, hl⟩
  · exact .inl h
  · exact .inr ⟨hr, ⟨hb, h0, ha 3 (by decide) (by omega)⟩, hl⟩

/-- **The first null check**: a null block ends at `handle_error`; else `log_n` is `0` or not. -/
theorem a1_step (hp : Placed code k) (hpre : EvalSkPre rt S σ0 N m0) (hS : 64 ≤ S)
    (hA : AtS k m0 σ0 S a1 (PA1 rt σ0 m0 N) g st) :
    Eventually (step1 Host.exe) (fun st' => AllocStop st' ∨ (∃ g', AtS k m0 σ0 S b1 (PB1 rt σ0 m0 N) g' st') ∨
      ∃ g', AtS k m0 σ0 S b2 (PB2 rt σ0 m0 N) g' st') st := by
  obtain ⟨σ, hrun, hcase⟩ := hA.p
  have hN := hpre.2.2.2.2.1
  have h4 := n_ghost hpre hA
  have hg := gb_of hA std_a1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wA1 ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · refine .done _ (.inl (.inr ⟨hpc.1, ?_⟩))
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 8) rfl]
    show BitVec.ofNat 64 8 ≠ 0
    decide
  · have h0 : g 30 ≠ 0 := fun h => by
      have := hc.2.1
      rw [ev_test] at this
      simp [envAt_var, h] at this
    have hNz : N = 0 := by
      have := hc.1
      rw [ev_test] at this
      simp only [envAt_var, beq_iff_eq] at this
      rw [← h4, this]; rfl
    have hone := hcase.resolve_left h0
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hr := hrun.leaf hA hm (lim := []) (by decide +kernel) fun a h => (inLim_nil h).elim
    refine .done _ (.inr (.inl ⟨_, hA.next (B := b1) hm hpc (σ := []) (p := 14) (lim := []) (by decide +kernel)
      (fresh_blk hpre hS (hg.sub fun _ _ => rfl) std_b1 (l := [(30, 8)]) rfl rfl (fun q hq => ?_) (by simp)) ?_
      (bd_edge hpre hA std_a1 std_b1 rfl rfl _)
      (cov_heap (std_frame std_a1) (std_frame std_b1) rfl (std_dirty std_b1) (std_dirty std_a1)
        fun a h => (inLim_nil h).elim)
      ⟨hNz, σ, hone.step hr hk⟩⟩))
    · simp only [List.mem_singleton] at hq
      subst hq
      exact blk_part (o := 0) hone.2.1.1 hk (by simp [gOf, sv, Sym.eval]; rfl) (by decide) (by omega)
    · intro q hq
      simp only [b1, mk, List.mem_singleton] at hq
      subst hq
      show g 30 = (b1.envAt k _ st'.data).base 14 + BitVec.ofInt 64 0
      rw [Env.base_eq (show (b1.envAt k _ st'.data).regions[14]? = some (g 30, 8) from rfl)]
      exact (BitVec.add_zero _).symm
  · have h0 : g 30 ≠ 0 := fun h => by
      have := hc.2.1
      rw [ev_test] at this
      simp [envAt_var, h] at this
    have hNz : N ≠ 0 := fun h => by
      have := hc.1
      rw [ev_test] at this
      have e : g 4 = 0#64 := BitVec.eq_of_toNat_eq (h4.trans h)
      simp [envAt_var, e] at this
    have hone := hcase.resolve_left h0
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hr := hrun.leaf hA hm (lim := []) (by decide +kernel) fun a h => (inLim_nil h).elim
    exact .done _ (.inr (.inr ⟨_, hA.next (B := b2) hm hpc (σ := []) (p := 14) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) (fun q hq => by cases hq) (bd_edge hpre hA std_a1 std_b2 rfl rfl _)
      (cov_heap (std_frame std_a1) (std_frame std_b2) rfl (std_dirty std_b2) (std_dirty std_a1)
        fun a h => (inLim_nil h).elim)
      ⟨hNz, σ, hone.step hr hk⟩⟩))

end

end

end ProverAsm.Whir.X64.EvalSk
