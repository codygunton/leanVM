module

public import ProverAsm.Bus.X64.LeaveGroups.BsStep

/-!
# `leave_groups`: the search's last test

From `b6` (`Inp.b6_step`): the index `pp` is the low end plus whether its run starts at or before `16 gi`
(`KitCovered.bs_final`). With `pp = 0` no run covers the group, so the fold wrote it: its copy (`Inp.b6_copy`);
else the end of the run before the index (`Inp.b6_end`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.Products.Closure (pp BsInv)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- The search's index, as the code adds its last test's flag. -/
theorem idx_eval [Kraken.Labels] {env : Env} {c : SBool} {v : Nat} (h41 : env.vars 41 = BitVec.ofNat 64 v) :
    (Sym.bin .add .W64 (.var 41) (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0)))).eval env =
      BitVec.ofNat 64 (v + if c.eval env then 1 else 0) := by
  rw [add_eval]
  show env.vars 41 + BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
    (if c.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [h41]
  cases c.eval env
  · show BitVec.ofNat 64 v + BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = _
    rw [show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 by decide]
    simp
  · show BitVec.ofNat 64 v + BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = _
    rw [show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = BitVec.ofNat 64 1 by decide,
      ← BitVec.ofNat_add]
    simp

/-- `a - 16`, as the code adds `-16`. -/
theorem add_m16 {a : Nat} (h : 16 ≤ a) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - 16) = BitVec.ofNat 64 (a - 16) := by
  rw [show BitVec.ofNat 64 (2 ^ 64 - 16) = -BitVec.ofNat 64 16 from rfl, ← BitVec.sub_eq_add_neg, ofNat_sub64 h]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- **The index**, at the last test. -/
theorem Inp.b6_vals (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g st) :
    ∃ gi, InGroup rt σ0 m0 ly b gi g st.data ∧ g 36 = BitVec.ofNat 64 (16 * gi) ∧
      idxS.eval (b6.envAt k g st.data) = BitVec.ofNat 64 (pp ly.ones (16 * gi)) := by
  obtain ⟨gi, base, hG, h36, hinv, h41, h42, h39⟩ := hA.p
  have hl16 := I.len16
  have hlt : base < ly.ones.length := by have := hinv.2.1; omega
  have hstd : StdL b6 = true := by decide
  have hb6 : (b6.envAt k g st.data).regions[6]? = some (b.op + BitVec.ofNat 64 (16 * base - 0), 16) := by
    show some (g 39, 16) = _
    rw [h39, h42, Nat.sub_zero]
  have hrun := (I.run_load hA (fun a h ↦ I.frame_lim hS hA hstd h) hlt (o := 0) (by omega) hb6).1
  have hx := ((I.ones_at.2 base hlt).1).1
  have hs : 16 * gi < 2 ^ 64 := by
    have : gi < nG ly := hG.2.1
    have : 1536 * nG ly < 2 ^ 63 := I.size
    omega
  have hc : (SBool.or (.cmp .ult .W64 (.load 6 0 8) (.var 36)) (.cmp .eq .W64 (.load 6 0 8) (.var 36))).eval
      (b6.envAt k g st.data) = decide ((ly.ones[base]'hlt).1 ≤ 16 * gi) := by
    show (CmpOp.apply .ult .W64 ((b6.envAt k g st.data).load 6 0 8) (g 36) ||
      CmpOp.apply .eq .W64 ((b6.envAt k g st.data).load 6 0 8) (g 36)) = _
    rw [hrun, h36, ult_ofNat hx hs, eq_ofNat hx hs]
    by_cases h : (ly.ones[base]'hlt).1 < 16 * gi
    · simp [h]; omega
    · by_cases h' : (ly.ones[base]'hlt).1 = 16 * gi <;> simp [h, h']
      omega
  refine ⟨gi, hG, h36, ?_⟩
  rw [idxS, idx_eval h41, hc, ProverAsm.Bus.X64.Products.Closure.bs_final I.sorted hinv,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  by_cases h : (ly.ones[base]'hlt).1 ≤ 16 * gi <;> simp [h]

/-- **No run at or before the group**: its copy. -/
theorem Inp.b6_copy (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (b6.envAt k g st.data) wB6.S0 st'.data)
    (hc : (SBool.cmp .eq .W64 idxS (.lit 0)).eval (b6.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + cp.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, hG, -, hidx⟩ := I.b6_vals hS hA
  have hpl : pp ly.ones (16 * gi) < 2 ^ 64 := by
    have := ProverAsm.Bus.X64.Products.Closure.pp_le ly.ones (16 * gi); have := I.len16; omega
  have h0 : pp ly.ones (16 * gi) = 0 := by
    have := hc
    change CmpOp.apply .eq .W64 (idxS.eval _) (BitVec.ofNat 64 0) = true at this
    rw [hidx, eq_ofNat hpl (by decide)] at this
    simpa using this
  have hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false := by
    rw [ProverAsm.Bus.X64.Products.Closure.covered_eq, h0]
    rfl
  obtain ⟨grp, hgrp⟩ := I.written hG.2.1 hcv
  exact I.cp_enter hS hA (by decide) hG hgrp hcv hm hpc b6_cp
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)

/-- **A run at or before the group**: the end of the run before the index. -/
theorem Inp.b6_end (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (b6.envAt k g st.data) wB6.S1 st'.data)
    (hc : (SBool.cmp .eq .W64 idxS (.lit 0)).eval (b6.envAt k g st.data) = false)
    (hpc : st'.pc = Host.addrOf (k + b8.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 b8 (PB8 rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, hG, h36, hidx⟩ := I.b6_vals hS hA
  set E := b6.envAt k g st.data with hE
  set q := pp ly.ones (16 * gi) with hq
  have hql := ProverAsm.Bus.X64.Products.Closure.pp_le ly.ones (16 * gi)
  have hl16 := I.len16
  have hpos : 0 < q := by
    have := hc
    change CmpOp.apply .eq .W64 (idxS.eval _) (BitVec.ofNat 64 0) = false at this
    rw [hidx, eq_ofNat (by omega) (by decide)] at this
    simp only [decide_eq_false_iff_not] at this
    omega
  have hs : 16 * gi + 16 < 2 ^ 64 := by
    have : gi < nG ly := hG.2.1
    have : 1536 * nG ly < 2 ^ 63 := I.size
    omega
  have h43 := I.shl4 hidx hql
  have h24 : g 24 = b.op := hG.1.2.1.2.2.1
  have h39 : (Sym.bin .add .W64 (runAt (.bin .shl .W64 idxS (.lit 4))) (neg 16)).eval E =
      b.op + BitVec.ofNat 64 (16 * (q - 1) - 0) := by
    rw [add_eval, runAt, add_eval, h43]
    show g 24 + _ + BitVec.ofNat 64 (2 ^ 64 - 16) = _
    rw [h24, BitVec.add_assoc, add_m16 (by omega), Nat.sub_zero]
    congr 2
    omega
  have h44 : (Sym.bin .add .W64 (.lit 16) (.var 36)).eval E = BitVec.ofNat 64 (16 * gi + 16) := by
    rw [add_eval]
    show BitVec.ofNat 64 16 + g 36 = _
    rw [h36, ← BitVec.ofNat_add, Nat.add_comm]
  have hstd : StdL b6 = true := by decide
  obtain ⟨h17, h5, -⟩ := stdL_base hA hstd
  have he : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm.sameOutside_within hA.wf (edgeOk2_within b6_b8) a not_inLim_nil
  refine ⟨gOf σB8 (b6.envAt k g st.data), rfl,
    hA.next (B := b8) hm hpc (σ := σB8) (p := 6) (lim := []) b6_b8
    (I.run_fresh hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) (by decide) (by decide) (by decide)
      h17 h5 (j := q - 1) (o := 0) (by omega) (Nat.zero_le _) (by rw [← h39]; rfl))
    (fun a ha ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
    ⟨gi, hG.same he hm.df fun j hj ↦ ?_, hpos, h36, h44, h43, ?_⟩⟩
  · simp only [b8, cut, List.mem_singleton] at ha
    subst ha
    show (Sym.bin .add .W64 (.var 24) (.var 43)).eval _ = _
    have h39' : gOf σB8 E 39 = b.op + BitVec.ofNat 64 (16 * (q - 1) - 0) := h39
    rw [add_eval, Env.base_eq (b := gOf σB8 E 39) (n := 16) rfl, h39']
    show g 24 + (Sym.bin .shl .W64 idxS (.lit 4)).eval E = _ + BitVec.ofNat 64 16
    rw [h24, h43, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · show gOf σB8 E 39 = _
    exact h39.trans (by rw [Nat.sub_zero])

/-- **The search's last test.** -/
theorem Inp.b6_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st') ∨
      ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 b8 (PB8 rt σ0 m0 ly b) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB6 ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (I.b6_copy hS hA hm hc.1 hpc)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (I.b6_end hS hA hm hc.1 hpc)), trivial⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
