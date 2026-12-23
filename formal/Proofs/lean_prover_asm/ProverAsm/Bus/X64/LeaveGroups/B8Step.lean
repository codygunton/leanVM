module

public import ProverAsm.Bus.X64.LeaveGroups.B6Step

/-!
# `leave_groups`: the covering run's end

From `b8` (`Inp.b8_step`): the run before the index ends at or after `16 gi + 16`, so the runs cover the group:
its identity rows (`Inp.b8_ones`; the bound check's panic is unreachable, `64 gi + 63 < 64 n`); else the fold wrote
it: its copy (`Inp.b8_copy`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.Products.Closure (pp BsInv)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- The covering test: the run's end is below `16 gi + 16`. -/
def endBelow : SBool := .cmp .ult .W64 (.load 6 8 8) (.var 44)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- **Rows of the block as a cut's region 6**, born: new at the edge. -/
theorem Inp.rows_fresh (hS : 256 ≤ S) {B : Cut2} {σ : RtState} {g' : Nat → BitVec 64} {d : MachineData}
    {o n : Nat} (hon : o + n ≤ 1536 * nG ly) (hn : 0 < n) (hB : NewBlk σ0 m0 σ d (g' 26) (1536 * nG ly))
    (hlen : B.rs.length = 7) (hborn : 6 ∈ B.born)
    (hbr : ∀ r < 6, (B.regions g')[r]? = (baseRegs m0)[r]?)
    (h6 : (B.regions g')[6]? = some (g' 26 + BitVec.ofNat 64 o, n)) :
    Fresh2 m0 d (Out σ0 S m0) B g' 6 := by
  have hBnw := hB.2.1
  unfold NoWrap at hBnw
  refine fresh2_new hlen hborn h6 (fun i hi ↦ by rw [addr_add]; exact hB.1 _ (by omega))
    (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun r2 x2 n2 hne hb2 _ ↦ ?_) (fun i hi ↦ ?_)
  · have hr6 : r2 < 6 := by
      have := regions_lt (B := B.toCut) (g' := g') hb2
      omega
    rw [hbr r2 hr6] at hb2
    have hm := List.mem_of_getElem? hb2
    have hn2 : 0 < n2 := by
      simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      omega
    exact apart_of_pt hn hn2 fun i hi t ht he ↦ by
      obtain ⟨hm0, hn0, -⟩ := I.base_facts hS hm ht
      exact old_new hB (show o + i < 1536 * nG ly by omega) hm0 hn0 (by rw [← he, addr_add])
  · rw [addr_add]
    rcases (hB.2.2 _ (show o + i < 1536 * nG ly by omega)).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **The run's end**, at `b8`. -/
theorem Inp.b8_vals (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b8 (PB8 rt σ0 m0 ly b) g st) :
    ∃ gi, InGroup rt σ0 m0 ly b gi g st.data ∧ 0 < pp ly.ones (16 * gi) ∧
      endBelow.eval (b8.envAt k g st.data) =
        !ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) := by
  obtain ⟨gi, hG, hpos, h36, h44, h43, h39⟩ := hA.p
  have hl16 := I.len16
  have hql := ProverAsm.Bus.X64.Products.Closure.pp_le ly.ones (16 * gi)
  set q := pp ly.ones (16 * gi)
  have hlt : q - 1 < ly.ones.length := by omega
  have hstd : StdL b8 = true := by decide
  have hb6 : (b8.envAt k g st.data).regions[6]? = some (b.op + BitVec.ofNat 64 (16 * (q - 1) - 0), 16) := by
    show some (g 39, 16) = _
    rw [h39, Nat.sub_zero]
  have hrun := (I.run_load hA (fun a h ↦ I.frame_lim hS hA hstd h) hlt (o := 0) (by omega) hb6).2
  have hx := ((I.ones_at.2 (q - 1) hlt).2).1
  have hs : 16 * gi + 16 < 2 ^ 64 := by
    have : gi < nG ly := hG.2.1
    have : 1536 * nG ly < 2 ^ 63 := I.size
    omega
  refine ⟨gi, hG, hpos, ?_⟩
  show CmpOp.apply .ult .W64 ((b8.envAt k g st.data).load 6 (0 + 8) 8) (g 44) = _
  rw [hrun, h44, ult_ofNat hx hs, ProverAsm.Bus.X64.Products.Closure.covered_eq,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  by_cases h : (ly.ones[q - 1]'hlt).2 < 16 * gi + 16 <;> simp [h]
  omega

/-- **The runs cover the group**: its identity rows. -/
theorem Inp.b8_ones (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b8 (PB8 rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (b8.envAt k g st.data) wB8.S1 st'.data)
    (hc : endBelow.eval (b8.envAt k g st.data) = false)
    (hpc : st'.pc = Host.addrOf (k + on.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, hG, -, hcv⟩ := I.b8_vals hS hA
  rw [hc] at hcv
  have hcv' : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = true := by
    simpa using hcv.symm
  set E := b8.envAt k g st.data with hE
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, -⟩, hgi, ⟨-, -, -, -, h34⟩, hrows⟩ := id hG
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have he : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm.sameOutside_within hA.wf (edgeOk2_within b8_on) a not_inLim_nil
  have hstd : StdL b8 = true := by decide
  have hbr : ∀ r < 6, (on.regions (gOf σOn E))[r]? = (baseRegs m0)[r]? := fun r hr ↦ by
    have := stdL_region_eq hA hstd (d := st.data) hr
    rw [stdL_region hstd hr] at this
    rw [Cut.regions_get, stdL_rs (show StdL on = true by decide) hr, ← this]
    obtain rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    all_goals rfl
  have h55 : gOf σOn E 55 = g 26 + BitVec.ofNat 64 (1536 * gi + 96 * 0) := by
    show g 34 = _
    rw [h34, Nat.mul_zero, Nat.add_zero]
  refine ⟨gOf σOn (b8.envAt k g st.data), rfl,
    hA.next (B := on) hm hpc (σ := σOn) (p := 6) (lim := []) b8_on
    (I.rows_fresh hS (o := 1536 * gi + 96 * 0) (n := 96) (by omega) (by decide) (hB.kept hk) rfl (by decide) hbr
      (by show some (gOf σOn E 55, 96) = _; rw [h55]; rfl))
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
    ⟨gi, 0, hG.same he hm.df fun j hj ↦ ?_, by decide, hcv', rfl, ?_, ?_⟩⟩
  · simp only [on, cut, List.mem_singleton] at hq
    subst hq
    show (Sym.bin .add .W64 (.var 34) (.var 54)).eval _ = _
    rw [add_eval, Env.base_eq (b := gOf σOn E 55) (n := 96) rfl]
    show g 34 + BitVec.ofNat 64 0 = g 34 + BitVec.ofInt 64 0
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · show g 34 = g 34 + BitVec.ofNat 64 (96 * 0)
    exact (BitVec.add_zero _).symm
  · intro i hi t ht
    exact (he _).trans (hrows i (by omega) t ht)

/-- **The runs do not cover the group**: its copy. -/
theorem Inp.b8_copy (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b8 (PB8 rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (b8.envAt k g st.data) wB8.S2 st'.data)
    (hc : endBelow.eval (b8.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + cp.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, hG, -, hcv⟩ := I.b8_vals hS hA
  rw [hc] at hcv
  have hcv' : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false := by
    simpa using hcv.symm
  obtain ⟨grp, hgrp⟩ := I.written hG.2.1 hcv'
  exact I.cp_enter hS hA (by decide) hG hgrp hcv' hm hpc b8_cp
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)

/-- **The covering run's end.** The bound check's panic: `64 gi + 63 < 64 n`. -/
theorem Inp.b8_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 b8 (PB8 rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 on (POn rt σ0 m0 ly b) g' st') ∨
      ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wB8 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (I.b8_ones hS hA hm ?_ hpc)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (I.b8_copy hS hA hm ?_ hpc)), trivial⟩
  · exfalso
    obtain ⟨gi, ⟨⟨-, ⟨hpos, -, -, -, -, h29⟩, -⟩, hgi, ⟨h27, -⟩, -⟩, -⟩ := I.b8_vals hS hA
    have hsz : 1536 * nG ly < 2 ^ 63 := I.size
    have h1 := hc.1
    change (!(CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.bin .shl .W64 (.var 27) (.lit 6)) (.lit 63)).eval
      (b8.envAt k g st.data)) (g 29))) = true at h1
    rw [add_eval, shl_eval (env := b8.envAt k g st.data) (n := .var 27) (c := 6) h27 (by decide) (by simp only [Nat.reducePow]; omega),
      show (Sym.lit 63).eval (b8.envAt k g st.data) = BitVec.ofNat 64 63 from rfl, ← BitVec.ofNat_add, h29,
      ult_ofNat (by simp only [Nat.reducePow]; omega) (by omega)] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.reducePow] at h1
    omega
  · have := hc.2.1
    simp only [SBool.eval, Bool.not_eq_true'] at this
    exact this
  · have := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at this
    exact this

end

end

end ProverAsm.Bus.X64.LeaveGroups
