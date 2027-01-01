module

public import ProverAsm.Bus.X64.LeaveGroups.B8Step

/-!
# `leave_groups`: a group's end

What a leaf that writes the frame and rows of the block keeps (`Inp.base_write`, `Inp.blk_not_lim`), and the end
of group `gi` (`Inp.grp_end`): its rows written, the next group's head `h`, or, after the last, the frees' cut `fr`
with every row written (`PFr`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Tables (Safe RtOk.write safe_live)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

@[expose] public section

/-- At the frees: `Base`, every row written. -/
def PFr [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ly : Layer) (b : LayerBufs)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base rt σ0 m0 ly b g d ∧ RowsBelow ly d.dmem (g 26) (64 * nG ly)

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- **`Base` across writes to the stack and the block**, the ghosts it names kept. -/
theorem Inp.base_write {g' : Nat → BitVec 64} {d d' : MachineData} (h : Base rt σ0 m0 ly b g d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hh : HoleKept d d')
    (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet m0 S a ∨ ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i)
    (hg : ∀ j, j ∈ [22, 23, 24, 25, 26, 28, 29, 35] → g' j = g j) : Base rt σ0 m0 ly b g' d' := by
  obtain ⟨hd, ⟨hpos, h23, h24, h25, h28, h29⟩, h35, ⟨σ, hrt, hl, hB, hn0, hal⟩, hgrp⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  have g26 : g' 26 = g 26 := hg 26 (by simp)
  refine ⟨hdf.trans hd, ⟨hpos, (hg 23 (by simp)).trans h23, (hg 24 (by simp)).trans h24,
      (hg 25 (by simp)).trans h25, (hg 28 (by simp)).trans h28, (hg 29 (by simp)).trans h29⟩,
    by rw [hg 35 (by simp), h35], ⟨σ, RtOk.write hrt hs hk hh fun a ha ↦ ?_, by rw [g26, hl],
      by rw [g26]; exact hB.kept hk, by rw [g26]; exact hn0, by rw [g26]; exact hal⟩,
    I.grp_frame hgrp hs fun a ha ↦ ?_⟩
  · rcases hR a ha with h | ⟨i, hi, rfl⟩
    · exact I.safe_stack hrt h
    · exact safe_live (x := (g 26, 1536 * nG ly)) hrt (by rw [hl]; exact List.mem_cons_self) (LayoutTables.inRange_add hi)
  · rcases hR a ha with h | ⟨i, hi, rfl⟩
    · exact .inr (.inr h)
    · exact (hB.2.2 i hi).1.imp_right .inl

/-- **A byte of the block outside region 6's first `hi` bytes is outside a leaf's ranges.** -/
theorem Inp.blk_not_lim (hS : 256 ≤ S) {E : Env} {σ : RtState} {d : MachineData} {p : BitVec 64}
    (hB : NewBlk σ0 m0 σ d p (1536 * nG ly))
    (hb0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 256, 264)) {lo n6 hi : Nat}
    (hb6 : E.regions[6]? = some (p + BitVec.ofNat 64 lo, n6)) (hlo : lo + hi ≤ 1536 * nG ly)
    {o : Nat} (ho : o < 1536 * nG ly) (hout : o < lo ∨ lo + hi ≤ o) :
    ¬InLim E [(0, 0, 256), (6, 0, hi)] (p + BitVec.ofNat 64 o) := by
  have hBnw := hB.2.1
  unfold NoWrap at hBnw
  have hpo : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat _ _ (by omega)
  rintro ⟨q, hq, x, sz, hx, h1, h2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨hS0, hS1⟩ := I.stack
    have h256 := rsp_sub (x := rspOf m0) (n := 256) (by omega)
    simp only at h1 h2
    rw [h256] at h1 h2
    obtain ⟨j, hj, hje⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 256) (a := p + BitVec.ofNat 64 o)
      (n := 264) (by rw [h256]; omega) (by rw [h256]; omega)
    obtain ⟨hm, hn, -⟩ := I.base_facts hS (x := (rspOf m0 - BitVec.ofNat 64 256, 264)) (by simp [baseRegs]) hj
    exact old_new hB ho hm hn hje.symm
  · rw [hb6, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    simp only at h1 h2
    rw [hpo, toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

omit I in
/-- The next group's ghosts. -/
theorem nx_loop {E : Env} {gi : Nat} (hl : Loop b gi (E.vars)) :
    Loop b (gi + 1) (gOf σNx E) := by
  obtain ⟨h27, h31, h32, h33, h34⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (Sym.bin .add .W64 (.var 27) (.lit 1)).eval E = _
    rw [add_eval]
    show E.vars 27 + BitVec.ofNat 64 1 = _
    rw [h27, BitVec.ofNat_add]
  · show (Sym.bin .add .W64 (.lit 1536) (.var 31)).eval E = _
    rw [add_eval]
    show BitVec.ofNat 64 1536 + E.vars 31 = _
    rw [h31, Nat.mul_succ, BitVec.ofNat_add]
    ac_rfl
  · show (Sym.bin .add .W64 (.lit 1536) (.var 32)).eval E = _
    rw [add_eval]
    show BitVec.ofNat 64 1536 + E.vars 32 = _
    rw [h32, show gOf σNx E 26 = E.vars 26 from rfl, Nat.mul_succ, ← Nat.add_assoc, BitVec.ofNat_add (1360 + _)]
    ac_rfl
  · show (Sym.bin .add .W64 (.lit 64) (.var 33)).eval E = _
    rw [add_eval]
    show BitVec.ofNat 64 64 + E.vars 33 = _
    rw [h33, Nat.mul_succ, BitVec.ofNat_add]
    ac_rfl
  · show (Sym.bin .add .W64 (.lit 1536) (.var 34)).eval E = _
    rw [add_eval]
    show BitVec.ofNat 64 1536 + E.vars 34 = _
    rw [h34, show gOf σNx E 26 = E.vars 26 from rfl, Nat.mul_succ, BitVec.ofNat_add]
    ac_rfl

/-- The loop's test: the next group's address is the groups' end exactly after the last. -/
theorem Inp.nx_test {E : Env} {gi : Nat} (hgi : gi < nG ly) (hl : Loop b gi (E.vars))
    (h35 : E.vars 35 = b.gp + BitVec.ofNat 64 (1536 * nG ly)) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1536) (.var 31)) (.var 35)).eval E = decide (gi + 1 = nG ly) := by
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have h31 := (nx_loop hl).2.1
  change CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.lit 1536) (.var 31)).eval E) (E.vars 35) = _
  rw [show (Sym.bin .add .W64 (.lit 1536) (.var 31)).eval E = gOf σNx E 31 from rfl, h31, h35]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : gi + 1 = nG ly
  · rw [h]; simp
  · have : b.gp + BitVec.ofNat 64 (1536 * (gi + 1)) ≠ b.gp + BitVec.ofNat 64 (1536 * nG ly) := fun he ↦ h (by
      have hgi' : 1536 * (gi + 1) < 2 ^ 64 := by omega
      have := (ofNat_eq_iff hgi' (by omega)).mp (add_left_cancel he)
      omega)
    simp [this, h]

/-- The facts after a group's last leaf: `Base`, the next group's ghosts. -/
theorem Inp.grp_after {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtL k S σ0 m0 A P g st) {gi : Nat} (hG : InGroup rt σ0 m0 ly b gi g st.data) {Sy : SState}
    {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy L = true)
    (hR : ∀ a, InLim (A.envAt k g st.data) L a → scratchRet m0 S a ∨
      ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i) :
    Base rt σ0 m0 ly b (gOf σNx (A.envAt k g st.data)) st'.data ∧
      Loop b (gi + 1) (gOf σNx (A.envAt k g st.data)) :=
  ⟨I.base_write hG.1 (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf) (holeKept_of_match hm hA.wf rfl) hm.df hR fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl,
    nx_loop hG.2.2.1⟩

/-- The loop's test, as the walk's condition. -/
abbrev nxS : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 1536) (.var 31)) (.var 35)

/-- **A group's end, more groups left**: the next group's head. -/
theorem Inp.end_next {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtL k S σ0 m0 A P g st) {gi : Nat} (hG : InGroup rt σ0 m0 ly b gi g st.data) {Sy : SState}
    {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data) {L : List (Nat × Nat × Nat)}
    (hpc : st'.pc = Host.addrOf (k + h.i)) (hok : edgeOk2 σNx A h 6 Sy L = true)
    (hR : ∀ a, InLim (A.envAt k g st.data) L a → scratchRet m0 S a ∨
      ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ L) a ∨ Hp σ0 m0 g a →
      InLim (h.envAt k (gOf σNx (A.envAt k g st.data)) st'.data) h.dirty a ∨
        Hp σ0 m0 (gOf σNx (A.envAt k g st.data)) a)
    (hrows : RowsBelow ly st'.data.dmem (g 26) (64 * (gi + 1)))
    (hc : nxS.eval (A.envAt k g st.data) = false) :
    ∃ g', (g' 27).toNat = (g 27).toNat + 1 ∧ AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g' st' := by
  obtain ⟨hB, hl⟩ := I.grp_after hA hG hm (edgeOk2_within hok) hR
  have hn : gi + 1 ≠ nG ly := by
    have := (I.nx_test (E := A.envAt k g st.data) hG.2.1 hG.2.2.1 hG.1.2.2.1).symm.trans hc
    simpa using this
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hgi := hG.2.1
  refine ⟨gOf σNx (A.envAt k g st.data), by rw [hl.1, hG.2.2.1.1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega,
    hA.next (B := h) hm hpc (σ := σNx) (p := 6) (lim := L) hok (fresh2_none (by decide))
    (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hcov
    ⟨hB, gi + 1, by have := hG.2.1; omega, hl, hrows⟩⟩

/-- **The last group's end**: every row written, the frees. -/
theorem Inp.end_last {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtL k S σ0 m0 A P g st) {gi : Nat} (hG : InGroup rt σ0 m0 ly b gi g st.data) {Sy : SState}
    {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data) {L : List (Nat × Nat × Nat)}
    (hpc : st'.pc = Host.addrOf (k + fr.i)) (hok : edgeOk2 σNx A fr 6 Sy L = true)
    (hR : ∀ a, InLim (A.envAt k g st.data) L a → scratchRet m0 S a ∨
      ∃ i < 1536 * nG ly, a = g 26 + BitVec.ofNat 64 i)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ L) a ∨ Hp σ0 m0 g a →
      InLim (fr.envAt k (gOf σNx (A.envAt k g st.data)) st'.data) fr.dirty a ∨
        Hp σ0 m0 (gOf σNx (A.envAt k g st.data)) a)
    (hrows : RowsBelow ly st'.data.dmem (g 26) (64 * (gi + 1)))
    (hc : nxS.eval (A.envAt k g st.data) = true) :
    ∃ g', AtL k S σ0 m0 fr (PFr rt σ0 m0 ly b) g' st' := by
  obtain ⟨hB, -⟩ := I.grp_after hA hG hm (edgeOk2_within hok) hR
  have hn : gi + 1 = nG ly := by
    have := (I.nx_test (E := A.envAt k g st.data) hG.2.1 hG.2.2.1 hG.1.2.2.1).symm.trans hc
    simpa using this
  exact ⟨_, hA.next (B := fr) hm hpc (σ := σNx) (p := 6) (lim := L) hok (fresh2_none (by decide))
    (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hcov ⟨hB, hn ▸ hrows⟩⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
