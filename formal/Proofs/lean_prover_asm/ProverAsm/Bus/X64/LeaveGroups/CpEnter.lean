module

public import ProverAsm.Bus.X64.LeaveGroups.HStep

/-!
# `leave_groups`: into a group's copy

`Inp.cp_enter`: from a cut where group `gi` is known written and not covered, a leaf that writes nothing reaches
the copy of its first `F192x8` (`cp`, `j = 0`): its rows (region 6, born, in the rows' block) and the `F192x8`
(region 7, read-only, in the groups' buffer) are new (`Inp.cp_fresh`). From `h` with no runs (`Inp.h_copy`), and
the head's step (`Inp.h_step`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.Products.Closure (pp)
open ProverAsm.Commit.X64.Absorb (usizeAt_unique)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

theorem sub_eval [Kraken.Labels] {env : Env} (x y : Sym) :
    (Sym.bin .sub .W64 x y).eval env = x.eval env - y.eval env := by
  simp [Sym.eval, BinOp.apply, low, ext]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- The groups fit their buffer, a block of the state's. -/
theorem Inp.grp_mem (hpos : 0 < nG ly) : nG ly ≤ b.gcap ∧ (b.gp, 1536 * b.gcap) ∈ b.blocks := by
  obtain ⟨-, -, ⟨gp, hgv, -⟩, -⟩ := I.lay
  obtain ⟨cap, h0, h8, -, hle, -⟩ := hgv
  have hgp : gp = b.gp := BitVec.eq_of_toNat_eq
    (usizeAt_unique (by rwa [show off (off (reg m0 .rdi) 24) 8 = off (reg m0 .rdi) 32 from addr_add _ 24 8] at h8)
      I.bufs.2.2.2.1)
  have hc : cap = b.gcap := usizeAt_unique h0 I.bufs.2.2.1
  have hle' : nG ly ≤ b.gcap := by rw [← hc]; exact hle
  refine ⟨hle', ?_⟩
  simp only [LayerBufs.blocks, List.mem_filter]
  exact ⟨by simp, by simp only [decide_eq_true_eq]; omega⟩

/-- **A byte of the groups**: data memory at the entry, not the runtime's, not the stack's; the groups do not
wrap. -/
theorem Inp.grp_facts (hpos : 0 < nG ly) :
    NoWrap b.gp (1536 * nG ly) ∧ ∀ i < 1536 * nG ly, (m0.dmem.get? (b.gp + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (b.gp + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b.gp + BitVec.ofNat 64 i) := by
  obtain ⟨hle, hx⟩ := I.grp_mem hpos
  have hnw := (I.region (blocks_regs (m0 := m0) (ly := ly) hx)).1.1
  unfold NoWrap at hnw
  simp only at hnw
  exact ⟨by unfold NoWrap; omega, fun i hi ↦ I.blk_facts hx (by simp only; omega)⟩

/-- The state and the groups are apart. -/
theorem Inp.state_grp (hpos : 0 < nG ly) : Apart (reg m0 .rdi) 104 b.gp (1536 * nG ly) := by
  obtain ⟨hle, hx⟩ := I.grp_mem hpos
  have hap := (I.apart_blocks hx).2.1
  unfold Apart at hap ⊢
  simp only at hap
  omega

/-- **The copy's new regions**: its rows at `g 26 + 1536 gi + 24 j` (region 6, born) and its `F192x8` at
`gp + 1536 gi + 192 j` (region 7, read-only). -/
theorem Inp.cp_fresh (hS : 256 ≤ S) {σ : RtState} {g' : Nat → BitVec 64} {d : MachineData}
    {gi j : Nat} (hgi : gi < nG ly) (hj : j < 8) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hB : NewBlk σ0 m0 σ d (g' 26) (1536 * nG ly))
    (hbr : ∀ r < 6, (cp.regions g')[r]? = (baseRegs m0)[r]?)
    (h52 : g' 52 = g' 26 + BitVec.ofNat 64 (1536 * gi + 24 * j))
    (h53 : g' 53 = b.gp + BitVec.ofNat 64 (1536 * gi + 192 * j)) :
    Fresh2 m0 d (Out σ0 S m0) cp g' 6 := by
  have hpos : 0 < nG ly := by omega
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  obtain ⟨hgnw, hgf⟩ := I.grp_facts hpos
  have hBnw := hB.2.1
  unfold NoWrap at hgnw hBnw
  -- the copy's bytes, as bytes of the block and of the groups
  have hr6 : ∀ i < 1368, g' 52 + BitVec.ofNat 64 i = g' 26 + BitVec.ofNat 64 (1536 * gi + 24 * j + i) :=
    fun i _ ↦ by rw [h52, addr_add]
  have hr7 : ∀ i < 192, g' 53 + BitVec.ofNat 64 i = b.gp + BitVec.ofNat 64 (1536 * gi + 192 * j + i) :=
    fun i _ ↦ by rw [h53, addr_add]
  have hin6 : ∀ i < 1368, 1536 * gi + 24 * j + i < 1536 * nG ly := fun i hi ↦ by omega
  have hin7 : ∀ i < 192, 1536 * gi + 192 * j + i < 1536 * nG ly := fun i hi ↦ by omega
  have hx52 : (g' 52).toNat = (g' 26).toNat + (1536 * gi + 24 * j) := by
    rw [h52, toNat_add_ofNat _ _ (by omega)]
  have hx53 : (g' 53).toNat = b.gp.toNat + (1536 * gi + 192 * j) := by
    rw [h53, toNat_add_ofNat _ _ (by omega)]
  -- a byte of the regions every cut has is neither
  have hbase : ∀ r2 < 6, ∀ x2 n2, (cp.regions g')[r2]? = some (x2, n2) →
      0 < n2 ∧ ∀ t < n2, (m0.dmem.get? (x2 + BitVec.ofNat 64 t)).isSome ∧ ¬σ0.own (x2 + BitVec.ofNat 64 t) ∧
        ((rspOf m0).toNat - 256 ≤ (x2 + BitVec.ofNat 64 t).toNat ∨ ¬scratchRet m0 S (x2 + BitVec.ofNat 64 t)) := by
    intro r2 hr2 x2 n2 hb2
    rw [hbr r2 hr2] at hb2
    have hm := List.mem_of_getElem? hb2
    refine ⟨?_, fun t ht ↦ I.base_facts hS hm ht⟩
    simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    omega
  intro r hr x n hxn
  have hr67 : r = 6 ∨ r = 7 := by
    rcases Nat.lt_or_ge r 8 with h | h
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [cp, cut, baseRs]; omega)] at hxn; cases hxn
  rcases hr67 with rfl | rfl
  · -- the rows
    have hx : (cp.regions g')[6]? = some (g' 52, 1368) := rfl
    rw [hx, Option.some.injEq, Prod.mk.injEq] at hxn
    obtain ⟨rfl, rfl⟩ := hxn
    refine ⟨fun i hi ↦ by rw [hr6 i hi]; exact hB.1 _ (hin6 i hi), by unfold NoWrap; rw [hx52]; omega,
      fun r2 x2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd h (by decide), fun _ i hi ↦ ?_⟩
    · rcases Nat.lt_or_ge r2 6 with h6 | h6
      · obtain ⟨hn2, hf⟩ := hbase r2 h6 x2 n2 hb2
        exact apart_of_pt (by decide) hn2 fun i hi t ht he ↦ by
          obtain ⟨hm, hn, -⟩ := hf t ht
          exact old_new hB (hin6 i hi) hm hn (he ▸ hr6 i hi)
      · have hr7 : r2 = 7 := by
          rcases Nat.lt_or_ge r2 8 with h | h
          · omega
          · rw [Cut.regions_get, List.getElem?_eq_none (by simp [cp, cut, baseRs]; omega)] at hb2; cases hb2
        subst hr7
        have hx7 : (cp.regions g')[7]? = some (g' 53, 192) := rfl
        rw [hx7, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact apart_of_pt (by decide) (by decide) fun i hi t ht he ↦ by
          obtain ⟨hm, hn, -⟩ := hgf _ (hin7 t ht)
          exact old_new hB (hin6 i hi) hm hn (by rw [← hr7 t ht, ← he, hr6 i hi])
    · rw [hr6 i hi]
      rcases (hB.2.2 _ (hin6 i hi)).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
  · -- the `F192x8`
    have hx : (cp.regions g')[7]? = some (g' 53, 192) := rfl
    rw [hx, Option.some.injEq, Prod.mk.injEq] at hxn
    obtain ⟨rfl, rfl⟩ := hxn
    refine ⟨fun i hi ↦ by rw [hr7 i hi]; exact hk.getRt (hgf _ (hin7 i hi)).2.1 (hgf _ (hin7 i hi)).1, by unfold NoWrap; rw [hx53]; omega,
      fun r2 x2 n2 hne hb2 hro ↦ ?_, fun _ i hi ↦ ?_, fun h ↦ absurd h (by decide)⟩
    · have hro2 : r2 ∉ cp.ro := hro.resolve_left (by decide)
      rcases Nat.lt_or_ge r2 6 with h6 | h6
      · rw [hbr r2 h6] at hb2
        obtain rfl | rfl | h25 : r2 = 0 ∨ r2 = 1 ∨ (2 ≤ r2 ∧ r2 < 6) := by omega
        · simp only [baseRegs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          exact (I.frame_apart hS (x := (_, 192)) (by simp) fun i hi ↦ by
            rw [hr7 i hi]; exact (hgf _ (hin7 i hi)).2.2).symm
        · simp only [baseRegs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          have hap := I.state_grp hpos
          unfold Apart at hap ⊢
          rw [hx53]
          omega
        · exact absurd (show r2 ∈ cp.ro by
            obtain rfl | rfl | rfl | rfl : r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5 := by omega
            all_goals decide) hro2
      · have hr6' : r2 = 6 := by
          rcases Nat.lt_or_ge r2 8 with h | h
          · omega
          · rw [Cut.regions_get, List.getElem?_eq_none (by simp [cp, cut, baseRs]; omega)] at hb2; cases hb2
        subst hr6'
        have hx6 : (cp.regions g')[6]? = some (g' 52, 1368) := rfl
        rw [hx6, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        exact apart_of_pt (by decide) (by decide) fun i hi t ht he ↦ by
          obtain ⟨hm, hn, -⟩ := hgf _ (hin7 i hi)
          exact old_new hB (hin6 t ht) hm hn (by rw [← hr7 i hi, he, hr6 t ht])
    · rw [hr7 i hi]
      exact I.not_out (hgf _ (hin7 i hi)).2.1 (hgf _ (hin7 i hi)).2.2

/-- **Into the copy of a written group not covered**, from a cut whose leaf writes nothing. -/
theorem Inp.cp_enter (hS : 256 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtL k S σ0 m0 A P g st) (hstd : StdL A = true) {gi : Nat} {grp : ProverAsm.Model.Gkr.Vertical.Group}
    (hG : InGroup rt σ0 m0 ly b gi g st.data) (hgrp : ly.groups[gi]? = some (some grp))
    (hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false)
    {S0 : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + cp.i)) (hok : edgeOk2 σCp A cp 6 S0 [] = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ []) a ∨ Hp σ0 m0 g a →
      InLim (cp.envAt k (gOf σCp (A.envAt k g st.data)) st'.data) cp.dirty a ∨
        Hp σ0 m0 (gOf σCp (A.envAt k g st.data)) a) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st' := by
  set E := A.envAt k g st.data with hE
  have he : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm.sameOutside_within hA.wf (edgeOk2_within hok) a not_inLim_nil
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨⟨-, -, -, ⟨σ, -, -, hB, -⟩, -⟩, hgi, ⟨-, h31, h32, h33, -⟩, -⟩ := id hG
  have h52 : gOf σCp E 52 = g 26 + BitVec.ofNat 64 (1536 * gi + 24 * 0) := by
    show (Sym.bin .sub .W64 (.var 32) (.lit 1360)).eval E = _
    rw [sub_eval]
    show g 32 - BitVec.ofNat 64 1360 = _
    rw [h32, Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 1360),
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have h53 : gOf σCp E 53 = b.gp + BitVec.ofNat 64 (1536 * gi + 192 * 0) := by
    show g 31 = _
    rw [h31, Nat.mul_zero, Nat.add_zero]
  have hbr : ∀ r < 6, (cp.regions (gOf σCp E))[r]? = (baseRegs m0)[r]? := fun r hr ↦ by
    have := stdL_region_eq hA hstd (d := st.data) hr
    rw [stdL_region hstd hr] at this
    rw [Cut.regions_get, stdL_rs (show StdL cp = true by decide) hr, ← this]
    obtain rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    all_goals rfl
  refine ⟨gOf σCp (A.envAt k g st.data), rfl,
    hA.next (B := cp) hm hpc (σ := σCp) (p := 6) (lim := []) hok
    (I.cp_fresh hS hgi (by decide) (hA.kept.trans hk) (hB.kept hk) hbr h52 h53) (fun q hq ↦ ?_)
    (fun q hq ↦ by cases hq) hcov
    ⟨gi, 0, grp, hG.same he hm.df fun j hj ↦ ?_, by decide, hgrp, hcv, rfl, ?_, h52, h53,
      fun j' hj' ↦ absurd hj' (Nat.not_lt_zero _)⟩⟩
  · simp only [cp, cut, List.mem_singleton] at hq
    subst hq
    show (Sym.bin .add .W64 (.var 31) (.var 50)).eval _ = _
    rw [add_eval, Env.base_eq (b := gOf σCp E 53) (n := 192) rfl]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · show g 33 = _
    rw [h33, Nat.add_zero]

/-- A group the runs do not cover was written by the fold. -/
theorem Inp.written {gi : Nat} (hgi : gi < nG ly)
    (hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false) :
    ∃ grp, ly.groups[gi]? = some (some grp) := by
  rw [Array.getElem?_eq_getElem hgi]
  cases hx : ly.groups[gi] with
  | none => exact absurd (I.cov gi hgi hx) (by rw [hcv]; decide)
  | some grp => exact ⟨grp, rfl⟩

/-- **No runs**: the copy of the group's first `F192x8`. -/
theorem Inp.h_copy (hS : 256 ≤ S) (hA : AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (h.envAt k g st.data) wH.S0 st'.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 25) (.var 25)) (.lit 0)).eval (h.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + cp.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, hG⟩ := ph_group hA.p
  obtain ⟨-, h25, hlt, -⟩ := I.h_ghosts (k := k) (st := st) hG
  have h0 : g 25 = 0 := (zero_test (.var 25) hc).mp rfl
  have hnil : ly.ones = [] := by
    rw [h25] at h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact List.eq_nil_of_length_eq_zero (this.trans rfl)
  have hcv : ProverAsm.Model.Gkr.Vertical.covered ly.ones (16 * gi) (16 * gi + 16) = false := by
    simp [ProverAsm.Model.Gkr.Vertical.covered, hnil]
  obtain ⟨grp, hgrp⟩ := I.written hG.2.1 hcv
  exact I.cp_enter hS hA (by decide) hG hgrp hcv hm hpc h_cp
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)

/-- **A group's head**: the copy, the search's last test or its first step. -/
theorem Inp.h_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g' st') ∨
      (∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g' st') ∨
      ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH ⟨trivial, trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (I.h_copy hS hA hm hc.1 hpc)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inl (I.h_one hS hA hm hc.1 hpc))),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inr (I.h_search hS hA hm hc.1 hc.2.1 hpc))), trivial⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
