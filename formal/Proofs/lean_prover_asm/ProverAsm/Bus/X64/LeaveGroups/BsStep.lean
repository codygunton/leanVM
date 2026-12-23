module

public import ProverAsm.Bus.X64.LeaveGroups.CpEnter

/-!
# `leave_groups`: the search's step

From `bs` (`Inp.bs_step`): the run at the middle read, the low end kept when it starts after `16 gi`, else moved to
the middle (`KitCovered.bs_step`); then another step while more than one run is left (`Inp.bs_more`), else the last
test (`Inp.bs_last`). `Inp.bs_vals`: the step's words.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.Products.Closure (pp BsInv)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

theorem ofNat_sub64 {a c : Nat} (h : c ≤ a) :
    BitVec.ofNat 64 (a - c) = BitVec.ofNat 64 a - BitVec.ofNat 64 c := by
  rw [eq_sub_iff_add_eq, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

theorem ofNat_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem eq_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : x = y
  · subst h; simp
  · simp [h, ofNat_eq_iff hx hy]

/-- The search's test: the run starts after `s`. -/
theorem above_eval [Kraken.Labels] {env : Env} {x s : Nat} (hl : env.load 6 0 8 = BitVec.ofNat 64 x)
    (h36 : env.vars 36 = BitVec.ofNat 64 s) (hx : x < 2 ^ 64) (hs : s < 2 ^ 64) :
    aboveS.eval env = decide (s < x) := by
  show (!(CmpOp.apply .ult .W64 (env.load 6 0 8) (env.vars 36)) &&
    !(CmpOp.apply .eq .W64 (env.load 6 0 8) (env.vars 36))) = _
  rw [hl, h36, ult_ofNat hx hs, eq_ofNat hx hs]
  by_cases h1 : x < s
  · simp [h1]; omega
  · by_cases h2 : x = s
    · simp [h2]
    · simp [h1, h2]; omega

/-- A word's shift by one, as `v / 2`. -/
theorem shr1_sym [Kraken.Labels] {env : Env} {n : Sym} {v : Nat} (hv : n.eval env = BitVec.ofNat 64 v)
    (h : v < 2 ^ 64) : (Sym.bin .shr .W64 n (.lit 1)).eval env = BitVec.ofNat 64 (v / 2) := shr1_eval hv h

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- **The step's words**: the new low end, size, half and middle. -/
theorem Inp.bs_vals (hS : 256 ≤ S) (hA : AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g st) :
    ∃ gi base size, InGroup rt σ0 m0 ly b gi g st.data ∧ g 36 = BitVec.ofNat 64 (16 * gi) ∧
      BsInv ly.ones (16 * gi) base size ∧ 1 < size ∧
      let base' := if 16 * gi < (ly.ones.getD (base + size / 2) (0, 0)).1 then base else base + size / 2
      let size' := size - size / 2
      BsInv ly.ones (16 * gi) base' size' ∧
      nbS.eval (bs.envAt k g st.data) = BitVec.ofNat 64 base' ∧
      sizeS.eval (bs.envAt k g st.data) = BitVec.ofNat 64 size' ∧ size' < 2 ^ 64 ∧ base' < 2 ^ 64 := by
  obtain ⟨gi, base, size, hG, h36, hinv, h1, h37, h38, h40, h41, h42, h39⟩ := hA.p
  have hl16 := I.len16
  obtain ⟨hmid, hinv'⟩ := ProverAsm.Bus.X64.Products.Closure.bs_step I.sorted hinv h1
  have hlen := hinv.2.1
  set mid := base + size / 2 with hmid_def
  have hstd : StdL bs = true := by decide
  have hb6 : (bs.envAt k g st.data).regions[6]? = some (b.op + BitVec.ofNat 64 (16 * mid - 0), 16) := by
    show some (g 39, 16) = _
    rw [h39, h42, Nat.sub_zero]
  have hrun := (I.run_load hA (fun a h ↦ I.frame_lim hS hA hstd h) hmid (o := 0) (by omega) hb6).1
  have hx := ((I.ones_at.2 mid hmid).1).1
  have hs : 16 * gi < 2 ^ 64 := by
    have : gi < nG ly := hG.2.1
    have : 1536 * nG ly < 2 ^ 63 := I.size
    omega
  have hab : aboveS.eval (bs.envAt k g st.data) = decide (16 * gi < (ly.ones[mid]'hmid).1) :=
    above_eval hrun h36 hx hs
  have hget : ly.ones.getD mid (0, 0) = ly.ones[mid]'hmid := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmid, Option.getD_some]
  refine ⟨gi, base, size, hG, h36, hinv, h1, hinv', ?_, ?_, by omega, ?_⟩
  · show (if aboveS.eval _ then g 37 else g 41) = _
    rw [hab, hget, h37, h41]
    by_cases hc : 16 * gi < (ly.ones[mid]'hmid).1
    · rw [ite_eq_left (by simpa using hc), ite_eq_left hc]
    · rw [ite_eq_right (by simpa using hc), ite_eq_right hc]
  · show g 38 - g 40 = _
    rw [h38, h40, ofNat_sub64 (by omega)]
  · split <;> omega

/-- `16 x`, as the code shifts a word holding `x`. -/
theorem Inp.shl4 {env : Env} {x : Sym} {v : Nat} (hv : x.eval env = BitVec.ofNat 64 v) (h : v ≤ ly.ones.length) :
    (Sym.bin .shl .W64 x (.lit 4)).eval env = BitVec.ofNat 64 (16 * v) := by
  have := I.len16
  rw [shl_eval hv (by decide) (by simp only [Nat.reducePow]; omega)]
  rfl

/-- **Another step**: more than one run left. -/
theorem Inp.bs_more (hS : 256 ≤ S) (hA : AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (bs.envAt k g st.data) wBs.S0 st'.data)
    (hc : (SBool.and (.not (.cmp .ult .W64 sizeS (.lit 1))) (.not (.cmp .eq .W64 sizeS (.lit 1)))).eval
      (bs.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + bs.i)) :
    ∃ g', g' 27 = g 27 ∧ (g' 38).toNat < (g 38).toNat ∧ AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, base, size, hG, h36, hinv, h1, hinv', hnb, hsz, hszl, hbl⟩ := I.bs_vals hS hA
  set E := bs.envAt k g st.data with hE
  set base' := if 16 * gi < (ly.ones.getD (base + size / 2) (0, 0)).1 then base else base + size / 2
  set size' := size - size / 2
  have h1' : 1 < size' := by
    have := hc
    change (!(CmpOp.apply .ult .W64 (sizeS.eval E) (BitVec.ofNat 64 1)) &&
      !(CmpOp.apply .eq .W64 (sizeS.eval E) (BitVec.ofNat 64 1))) = true at this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    rw [hsz, ult_ofNat hszl (by decide), eq_ofNat hszl (by decide)] at this
    simp only [decide_eq_false_iff_not] at this
    omega
  obtain ⟨hmid, -⟩ := ProverAsm.Bus.X64.Products.Closure.bs_step I.sorted hinv' h1'
  have hhalf : half2S.eval E = BitVec.ofNat 64 (size' / 2) := shr1_eval hsz hszl
  have hmid2 : mid2S.eval E = BitVec.ofNat 64 (base' + size' / 2) := by
    rw [mid2S, add_eval, hhalf, hnb, ← BitVec.ofNat_add, Nat.add_comm]
  have h42 := I.shl4 hmid2 hmid.le
  have h24 : g 24 = b.op := hG.1.2.1.2.2.1
  have h39 : (runAt (.bin .shl .W64 mid2S (.lit 4))).eval E = b.op + BitVec.ofNat 64 (16 * (base' + size' / 2) - 0) := by
    rw [runAt, add_eval, h42, Nat.sub_zero]
    show g 24 + _ = _
    rw [h24]
  have hstd : StdL bs = true := by decide
  obtain ⟨h17, h5, -⟩ := stdL_base hA hstd
  have he : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm.sameOutside_within hA.wf (edgeOk2_within bs_bs) a not_inLim_nil
  refine ⟨gOf σBs (bs.envAt k g st.data), rfl, ?_,
    hA.next (B := bs) hm hpc (σ := σBs) (p := 6) (lim := []) bs_bs
    (I.run_fresh hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) (by decide) (by decide) (by decide)
      h17 h5 (j := base' + size' / 2) (o := 0) hmid (Nat.zero_le _) (by rw [← h39]; rfl))
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
    ⟨gi, base', size', hG.same he hm.df fun j hj ↦ ?_, h36, hinv', h1', hnb, hsz, hhalf, hmid2, h42, ?_⟩⟩
  · obtain ⟨gi0, base0, size0, hG0, h360, hinv0, h10, h370, h380, h400, -⟩ := hA.p
    have hl16 := I.len16
    have hs0 : size0 < 2 ^ 64 := by have := hinv0.2.1; omega
    show (sizeS.eval E).toNat < _
    have e1 : (g 38).toNat = size0 := by rw [h380, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs0]
    have e2 : (g 40).toNat = size0 / 2 := by rw [h400, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [sizeS, sub_eval, show (Sym.var 38).eval E = g 38 from rfl, show (Sym.var 40).eval E = g 40 from rfl,
      BitVec.toNat_sub, e1, e2]
    omega
  · simp only [bs, cut, List.mem_singleton] at hq
    subst hq
    show (Sym.bin .add .W64 (.var 24) (.var 42)).eval _ = _
    rw [add_eval, Env.base_eq (b := (runAt (.bin .shl .W64 mid2S (.lit 4))).eval E) (n := 16) rfl]
    show (Sym.var 24).eval E + (Sym.bin .shl .W64 mid2S (.lit 4)).eval E = _ + BitVec.ofInt 64 0
    rw [← add_eval, show Sym.bin .add .W64 (.var 24) (.bin .shl .W64 mid2S (.lit 4)) = runAt _ from rfl]
    exact (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · show (runAt (.bin .shl .W64 mid2S (.lit 4))).eval E = b.op + (Sym.bin .shl .W64 mid2S (.lit 4)).eval E
    rw [h39, h42, Nat.sub_zero]

/-- **The last test**: one run left. -/
theorem Inp.bs_last (hS : 256 ≤ S) (hA : AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (bs.envAt k g st.data) wBs.S1 st'.data)
    (hc : (SBool.and (.not (.cmp .ult .W64 sizeS (.lit 1))) (.not (.cmp .eq .W64 sizeS (.lit 1)))).eval
      (bs.envAt k g st.data) = false)
    (hpc : st'.pc = Host.addrOf (k + b6.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, base, size, hG, h36, hinv, h1, hinv', hnb, hsz, hszl, hbl⟩ := I.bs_vals hS hA
  set E := bs.envAt k g st.data with hE
  set base' := if 16 * gi < (ly.ones.getD (base + size / 2) (0, 0)).1 then base else base + size / 2
  set size' := size - size / 2
  have h1' : size' = 1 := by
    have := hc
    change (!(CmpOp.apply .ult .W64 (sizeS.eval E) (BitVec.ofNat 64 1)) &&
      !(CmpOp.apply .eq .W64 (sizeS.eval E) (BitVec.ofNat 64 1))) = false at this
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false'] at this
    rw [hsz, ult_ofNat hszl (by decide), eq_ofNat hszl (by decide)] at this
    simp only [decide_eq_true_eq] at this
    omega
  rw [h1'] at hinv'
  have h42 := I.shl4 hnb (by have := hinv'.2.1; omega)
  have h24 : g 24 = b.op := hG.1.2.1.2.2.1
  have h39 : (runAt (.bin .shl .W64 nbS (.lit 4))).eval E = b.op + BitVec.ofNat 64 (16 * base' - 0) := by
    rw [runAt, add_eval, h42, Nat.sub_zero]
    show g 24 + _ = _
    rw [h24]
  have hstd : StdL bs = true := by decide
  obtain ⟨h17, h5, -⟩ := stdL_base hA hstd
  have he : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm.sameOutside_within hA.wf (edgeOk2_within bs_b6) a not_inLim_nil
  refine ⟨gOf σB6 (bs.envAt k g st.data), rfl,
    hA.next (B := b6) hm hpc (σ := σB6) (p := 6) (lim := []) bs_b6
    (I.run_fresh hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) (by decide) (by decide) (by decide)
      h17 h5 (j := base') (o := 0) (by have := hinv'.2.1; omega) (Nat.zero_le _) (by rw [← h39]; rfl))
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
    ⟨gi, base', hG.same he hm.df fun j hj ↦ ?_, h36, hinv', hnb, h42, ?_⟩⟩
  · simp only [b6, cut, List.mem_singleton] at hq
    subst hq
    show (Sym.bin .add .W64 (.var 24) (.var 42)).eval _ = _
    rw [add_eval, Env.base_eq (b := (runAt (.bin .shl .W64 nbS (.lit 4))).eval E) (n := 16) rfl]
    show (Sym.var 24).eval E + (Sym.bin .shl .W64 nbS (.lit 4)).eval E = _ + BitVec.ofInt 64 0
    rw [← add_eval, show Sym.bin .add .W64 (.var 24) (.bin .shl .W64 nbS (.lit 4)) = runAt _ from rfl]
    exact (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · show (runAt (.bin .shl .W64 nbS (.lit 4))).eval E = b.op + (Sym.bin .shl .W64 nbS (.lit 4)).eval E
    rw [h39, h42, Nat.sub_zero]

/-- **The search's step.** -/
theorem Inp.bs_step (hp : Placed code k) (hS : 256 ≤ S) (hA : AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', g' 27 = g 27 ∧ (g' 38).toNat < (g 38).toNat ∧ AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g' st') ∨
      ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBs ⟨trivial, trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (I.bs_more hS hA hm hc.1 hpc)),
    fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (I.bs_last hS hA hm hc.1 hpc)), trivial⟩

end

end

end ProverAsm.Bus.X64.LeaveGroups
