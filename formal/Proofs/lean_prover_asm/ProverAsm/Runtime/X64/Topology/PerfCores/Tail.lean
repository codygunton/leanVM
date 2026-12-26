module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public import ProverAsm.Runtime.X64.Topology.PerfCores.State
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the return, and the way to it from a list that is not one

`e1402_run`: the return, with the count in R14 and no live block. `e1395_run` frees the status before it. `e1333_run` is
the CPU list's error arm: the `Vec` is freed; the set is still empty, so it has nothing to free. `e2667_run` is the end
after the set is freed: the count is the lesser of the set's and the CPUs', or the CPUs' if the set was empty.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

sym_walk w1402 := run code jumpTargets [] 1402 frameS
sym_walk w1395 := run code jumpTargets [1402] 1395 (slotS "free")
sym_walk w1338 := run code jumpTargets [1343, 1395] 1338 frameS
sym_walk w1333 := run code jumpTargets [1338] 1333 (slotS "free")
sym_walk w2667 := run code jumpTargets [2673, 2686] 2667 (slotS "free")
sym_walk w2673 := run code jumpTargets [1402] 2673 frameS
sym_walk w2686 := run code jumpTargets [1402] 2686 frameS
sym_walk w2605 := run code jumpTargets [2612] 2605 (slotS "free")
sym_walk w2611 := run code jumpTargets [2612] 2611 frameS

public section

theorem pu_all (r : Reg64) (h : calleeSaved r = true) : r ∈ ([] : List Reg64) ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L Lx : List Blk} {m0 : MachineData}
  {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- **The return**: the count is in R14, and no block is left. -/
theorem e1402_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ [] ex st.data)
    (hR : σ0.live.Perm ([] ++ R)) (h1 : 1 ≤ (reg st.data .r14).toNat) (h2 : (reg st.data .r14).toNat < 2 ^ 64)
    (hpc : st.pc = Host.addrOf (k + 1402)) : Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  refine Cr.step0 (j := 0) (ex' := []) hp w1402 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial []
    (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel) ⟨fun st' h ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4⟩ := hC.fr.back h.hm rfl (by decide +kernel) (by decide +kernel) pu_all h.pc
  have hC1 := h.cr 840 rfl
  have e : reg st'.data .rax = reg st.data .r14 := h.hm.regs .rax _ rfl
  exact .done _ (.inl ⟨g1, g2, σ, hC1.body.eff hR (.refl _) (fun _ h ↦ h) g3 g4, by rw [e]; exact h1,
    by rw [e]; exact h2, hC1.rnd⟩)

/-- **The status freed**, from directive `1395`: its address is in RSI, its capacity and the count in their slots. -/
theorem e1395_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {sp sc cnt : BitVec 64} (hsc : (104, sc) ∈ ex) (hcnt : (64, cnt) ∈ ex)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk sp sc.toNat) ex st.data) (hR : σ0.live.Perm ([] ++ R))
    (hsi : reg st.data .rsi = sp) (h1 : 1 ≤ cnt.toNat) (h2 : cnt.toNat < 2 ^ 64)
    (hpc : st.pc = Host.addrOf (k + 1395)) : Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have ec : (Sym.load 0 104 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 1402)).toBitVec) = sc :=
    hC.fr.load (List.mem_append_left _ hsc)
  have en : (Sym.load 0 64 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 1402)).toBitVec) = cnt :=
    hC.fr.load (List.mem_append_left _ hcnt)
  refine Cr.step (j := 1402) (ex' := []) hp w1395 he hS1 hC [] [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.kept hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel) (fun _ h ↦ nomatch h)
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · have h0 : sc = 0 := ec.symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.1))
    have hC1 := h.cr 8 rfl
    rw [show bufBlk sp sc.toNat = [] from ite_eq_left (by rw [h0]; rfl)] at hC1
    have e14 : reg st1.data .r14 = cnt := (h.hm.regs .r14 _ rfl).trans en
    exact e1402_run hp he hS1 hC1 hR (by rw [e14]; exact h1) (by rw [e14]; exact h2) h.pc
  · have h0 : sc ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans h.hc.1) (ec.trans h0)
    have hL : bufBlk sp sc.toNat = [(sp, sc.toNat)] := ite_eq_right fun h1 ↦ h0 (BitVec.eq_of_toNat_eq h1)
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc ((h.hm.regs .rdi _ rfl).trans hsi) (n := sc.toNat)
      (L' := []) (by rw [hL]; exact .refl _) (by decide +kernel)) fun st2 ⟨⟨g1, σ', hC2⟩, g2, _⟩ ↦ ?_
    have e14 : reg st2.data .r14 = cnt := (g2 .r14 rfl).trans ((h.hm.regs .r14 _ rfl).trans en)
    exact e1402_run hp he hS1 hC2 hR (by rw [e14]; exact h1) (by rw [e14]; exact h2) g1

omit [Host] in
/-- The lesser of two values, as `cmovb` computes it. -/
theorem min2 [Kraken.Labels] {env : Env} {a b : Sym} : (Sym.ite (.cmp .ult .W64 a b) a b).eval env = b.eval env ∨
    ((Sym.ite (.cmp .ult .W64 a b) a b).eval env = a.eval env ∧ (a.eval env).toNat < (b.eval env).toNat) := by
  cases h : (SBool.cmp .ult .W64 a b).eval env
  · exact .inl (ite_false h)
  · exact .inr ⟨ite_true h, lt64 h⟩

/-- **The count**, from directive `2673` or `2686`: R15 is the set's, the slot `64` the CPUs'. -/
theorem count_end (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {cnt : BitVec 64} (hcnt : (64, cnt) ∈ ex)
    (hC : Cr rt S σ0 tb R m0 8 σ [] ex st.data) (hR : σ0.live.Perm ([] ++ R)) (h1 : 1 ≤ cnt.toNat)
    (h2 : cnt.toNat < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + 2673) ∨ st.pc = Host.addrOf (k + 2686)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  have en : (Sym.load 0 64 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = cnt :=
    hC.fr.load (List.mem_append_left _ hcnt)
  -- Both leaves of each walk, by RAX's value.
  have fin : ∀ {st1 : MachineState}, Cr rt S σ0 tb R m0 8 σ [] [] st1.data → 1 ≤ (reg st1.data .r14).toNat →
      (reg st1.data .r14).toNat < 2 ^ 64 → st1.pc = Host.addrOf (k + 1402) →
      Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st1 := fun h3 h4 h5 h6 ↦ e1402_run hp he hS h3 hR h4 h5 h6
  have small : ∀ {st1 : MachineState}, Cr rt S σ0 tb R m0 8 σ [] [] st1.data → reg st.data .r15 ≠ 0 →
      reg st1.data .r14 = (Sym.ite (.cmp .ult .W64 (.reg .r15) (.load 0 64 8)) (.reg .r15) (.load 0 64 8)).eval
        (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) → st1.pc = Host.addrOf (k + 1402) →
      Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st1 := fun h3 h4 h5 h6 ↦ by
    rcases min2 (env := cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) (a := .reg .r15) (b := .load 0 64 8)
      with h7 | ⟨h7, h8⟩
    · have e := h5.trans (h7.trans en)
      exact fin h3 (by rw [e]; exact h1) (by rw [e]; exact h2) h6
    · have e := h5.trans h7
      rw [en] at h8
      have h9 : 1 ≤ (reg st.data .r15).toNat := Nat.one_le_iff_ne_zero.mpr fun h ↦ h4 (BitVec.eq_of_toNat_eq h)
      exact fin h3 (by rw [e]; exact h9) (by rw [e]; exact Nat.lt_trans h8 h2) h6
  rcases hpc with hpc | hpc
  · exact Cr.step0 (j := 0) (ex' := []) hp w2673 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial []
      (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel)
      ⟨fun st1 h ↦ (by
          have e : reg st1.data .r14 = cnt := (h.hm.regs .r14 _ rfl).trans en
          exact fin (h.cr 8 rfl) (by rw [e]; exact h1) (by rw [e]; exact h2) h.pc),
        fun st1 h ↦ small (h.cr 8 rfl) (ne64 h.hc.1) (h.hm.regs .r14 _ rfl) h.pc, trivial⟩
  · exact Cr.step0 (j := 0) (ex' := []) hp w2686 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial []
      (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel)
      ⟨fun st1 h ↦ small (h.cr 8 rfl) (ne64 (not_true h.hc.1)) (h.hm.regs .r14 _ rfl) h.pc,
        fun st1 h ↦ (by
          have e : reg st1.data .r14 = cnt := (h.hm.regs .r14 _ rfl).trans en
          exact fin (h.cr 8 rfl) (by rw [e]; exact h1) (by rw [e]; exact h2) h.pc), trivial⟩

/-- **The end after the set is freed**, from directive `2667`: the status is freed, then the count. -/
theorem e2667_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {sp sc cnt : BitVec 64} (hsp : (56, sp) ∈ ex) (hsc : (104, sc) ∈ ex) (hcnt : (64, cnt) ∈ ex)
    (hms : missOk (kept ex) [(0, 0, 8)] = true) (hks : keptOk ex = true)
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk sp sc.toNat) ex st.data) (hR : σ0.live.Perm ([] ++ R))
    (h1 : 1 ≤ cnt.toNat) (h2 : cnt.toNat < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + 2667)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have ec : (Sym.load 0 104 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 2673)).toBitVec) = sc :=
    hC.fr.load (List.mem_append_left _ hsc)
  have es : (Sym.load 0 56 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 2673)).toBitVec) = sp :=
    hC.fr.load (List.mem_append_left _ hsp)
  refine Cr.step (j := 2673) (ex' := ex) hp w2667 he hS1 hC [] [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.kept hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) hms (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · have h0 : sc = 0 := ec.symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.1))
    have hC1 := h.cr 8 rfl
    rw [show bufBlk sp sc.toNat = [] from ite_eq_left (by rw [h0]; rfl)] at hC1
    exact count_end hp he hS1 hcnt hC1 hR h1 h2 (.inr h.pc)
  · have h0 : sc ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans h.hc.1) (ec.trans h0)
    have hL : bufBlk sp sc.toNat = [(sp, sc.toNat)] := ite_eq_right fun h1 ↦ h0 (BitVec.eq_of_toNat_eq h1)
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc ((h.hm.regs .rdi _ rfl).trans es) (n := sc.toNat)
      (L' := []) (by rw [hL]; exact .refl _) hks) fun st2 ⟨⟨g1, σ', hC2⟩, _⟩ ↦ ?_
    exact count_end hp he hS1 hcnt hC2 hR h1 h2 (.inl g1)

/-- **The CPUs' `Vec` freed**, from directive `2605`: its address is in RBX, R13 is `0` if it has no block. The other
blocks stay as they are. -/
theorem e2605_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {q : BitVec 64} {cap : Nat} (hms : missOk (kept ex) [(0, 0, 8)] = true)
    (hks : keptOk ex = true) (hms0 : missOk (kept ex) [] = true)
    (hC : Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap ++ Lx) ex st.data)
    (hbx : reg st.data .rbx = q) (h13 : reg st.data .r13 = 0 ↔ cap = 0) (hpc : st.pc = Host.addrOf (k + 2605)) :
    Eventually (step1 Host.exe) (fun st' ↦ Back rt S k σ0 tb R m0 ex 2612 Lx st' ∧
      ∀ b ∈ Lx, ∀ o < b.2, st'.data.dmem.get? (b.1 + BitVec.ofNat 64 o) =
        st.data.dmem.get? (b.1 + BitVec.ofNat 64 o)) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  refine Cr.step (j := 2611) (ex' := ex) hp w2605 he hS1 hC [] [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.kept hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) hms (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · have h0 : cap = 0 := h13.mp (zero64 h.hc.1)
    have hC1 := h.cr 8 rfl
    rw [show wordsBlk q cap = [] from ite_eq_left (by rw [h0])] at hC1
    exact .done _ ⟨⟨h.pc, σ, hC1⟩, fun b hb ↦ h.keeps he hC (List.mem_append_right _ hb)⟩
  · have h0 : cap ≠ 0 := fun h0 ↦ ne64 h.hc.1 (h13.mpr h0)
    have hL : wordsBlk q cap = [(q, 8 * cap)] := ite_eq_right (by omega)
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc ((h.hm.regs .rdi _ rfl).trans hbx) (n := 8 * cap)
      (L' := Lx) (by rw [hL]) hks) fun st2 ⟨⟨g1, σ', hC2⟩, _, g3⟩ ↦ ?_
    refine Cr.step0 (j := 0) (ex' := ex) hp w2611 he hS1 hC2 g1 (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩ trivial []
      (by decide +kernel) rfl (fun _ h ↦ h) hms0 ⟨fun st3 h3 ↦ ?_, trivial⟩
    exact .done _ ⟨⟨h3.pc, σ', h3.cr 8 rfl⟩, fun b hb o ho ↦ (h3.keeps he hC2 hb o ho).trans
      ((g3 b hb _ (inRange_at (hC2.blkRd hb).2 ho)).trans (h.keeps he hC (List.mem_append_right _ hb) o ho))⟩

/-- From directive `1338`: the set is empty (its mask is `0`), so only the status is left to free. -/
theorem e1338_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {sp sc cnt : BitVec 64} (hsp : (56, sp) ∈ ex) (hsc : (104, sc) ∈ ex) (hcnt : (64, cnt) ∈ ex)
    (hmk : (336, 0#64) ∈ ex)
    (hms : missOk (kept ex) [] = true) (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk sp sc.toNat) ex st.data)
    (hR : σ0.live.Perm ([] ++ R)) (h1 : 1 ≤ cnt.toNat) (h2 : cnt.toNat < 2 ^ 64)
    (hpc : st.pc = Host.addrOf (k + 1338)) : Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  have hS1 : fsz ≤ S := by omega
  have em : (Sym.load 0 336 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = 0#64 :=
    hC.fr.load (List.mem_append_left _ hmk)
  have es : (Sym.load 0 56 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = sp :=
    hC.fr.load (List.mem_append_left _ hsp)
  exact Cr.step0 (j := 0) (ex' := ex) hp w1338 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial []
    (by decide +kernel) rfl (fun _ h ↦ h) hms
    ⟨fun st1 h ↦ e1395_run hp hfr he hS hsc hcnt (h.cr 8 rfl) hR ((h.hm.regs .rsi _ rfl).trans es) h1 h2 h.pc,
      fun st1 h ↦ absurd em (ne64 h.hc.1), trivial⟩

/-- **The list's error arm**, from directive `1333`: the `Vec`'s address is in RDI. -/
theorem e1333_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {sp sc cnt cap q : BitVec 64} (hsp : (56, sp) ∈ ex) (hsc : (104, sc) ∈ ex) (hcnt : (64, cnt) ∈ ex)
    (hmk : (336, 0#64) ∈ ex) (hcap : (72, cap) ∈ ex) (hms : missOk (kept ex) [(0, 0, 8)] = true)
    (hks : keptOk ex = true) (hms0 : missOk (kept ex) [] = true)
    (hC : Cr rt S σ0 tb R m0 8 σ (wordsBlk q cap.toNat ++ bufBlk sp sc.toNat) ex st.data)
    (hR : σ0.live.Perm ([] ++ R)) (hdi : reg st.data .rdi = q) (h1 : 1 ≤ cnt.toNat) (h2 : cnt.toNat < 2 ^ 64)
    (hpc : st.pc = Host.addrOf (k + 1333)) : Eventually (step1 Host.exe) (Goal rt S σ0 tb m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have ec : (Sym.load 0 72 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 1338)).toBitVec) = cap :=
    hC.fr.load (List.mem_append_left _ hcap)
  refine Cr.step (j := 1338) (ex' := ex) hp w1333 he hS1 hC [] [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.kept hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) hms (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · have h0 : cap = 0 := ec.symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.1))
    have hC1 := h.cr 8 rfl
    rw [show wordsBlk q cap.toNat = [] from ite_eq_left (by rw [h0]; rfl)] at hC1
    exact e1338_run hp hfr he hS hsp hsc hcnt hmk hms0 hC1 hR h1 h2 h.pc
  · have h0 : cap ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans h.hc.1) (ec.trans h0)
    have h0' : cap.toNat ≠ 0 := fun h1 ↦ h0 (BitVec.eq_of_toNat_eq h1)
    have hL : wordsBlk q cap.toNat = [(q, 8 * cap.toNat)] := ite_eq_right (by omega)
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc ((h.hm.regs .rdi _ rfl).trans hdi) (n := 8 * cap.toNat)
      (L' := bufBlk sp sc.toNat) (by rw [hL]) hks) fun st2 ⟨⟨g1, σ', hC2⟩, _⟩ ↦ ?_
    exact e1338_run hp hfr he hS hsp hsc hcnt hmk hms0 hC2 hR h1 h2 g1

end

end

end ProverAsm.Runtime.Topo.PerfCores
