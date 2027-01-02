module

public import ProverAsm.Bus.X64.LeaveGroups.LoopFacts

/-!
# `leave_groups`: a group's head

From `h` (`Inp.h_step`), group `gi`'s head: with no runs, the copy of its first `F192x8` (`Inp.h_copy`: no run
covers it, so the fold wrote it); with one run, the search's last test (`Inp.h_one`); else its first step
(`Inp.h_search`). The leaves write nothing (`InGroup.same`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.Products.Closure (pp BsInv bs_init)
open ProverAsm.Bus.X64.LayoutTables.Tables (Safe RtOk.write)
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- `x << c`, `c < 64`, of a word holding `v`. -/
theorem shl_eval [Kraken.Labels] {env : Env} {n : Sym} {v c : Nat} (hv : n.eval env = BitVec.ofNat 64 v)
    (hc : c < 64) (h : 2 ^ c * v < 2 ^ 64) :
    (Sym.bin .shl .W64 n (.lit c)).eval env = BitVec.ofNat 64 (2 ^ c * v) := by
  have shl : ∀ x : BitVec 64, BinOp.apply .shl .W64 x (BitVec.ofNat 64 c) = x <<< c := fun x ↦ by
    simp only [BinOp.apply, low, ext, shiftCount, shiftMask]
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, show Width.W8.bits = 8 from rfl,
      show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 8 by omega),
      Nat.mod_eq_of_lt (show c < 2 ^ 6 by omega)]
    simp [Width.bits]
  simp only [Sym.eval, hv, shl]
  apply BitVec.eq_of_toNat_eq
  have hv' : v < 2 ^ 64 := by
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    nlinarith
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hv',
    Nat.mul_comm]

/-- `x >> 1` of a word holding `v`. -/
theorem shr1_eval [Kraken.Labels] {env : Env} {n : Sym} {v : Nat} (hv : n.eval env = BitVec.ofNat 64 v)
    (h : v < 2 ^ 64) : (Sym.bin .shr .W64 n (.lit 1)).eval env = BitVec.ofNat 64 (v / 2) := by
  have shr : ∀ x : BitVec 64, BinOp.apply .shr .W64 x (BitVec.ofNat 64 1) = x >>> 1 := fun x ↦ by
    simp [BinOp.apply, low, ext, shiftCount, shiftMask]
  simp only [Sym.eval, hv, shr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem lit_eval [Kraken.Labels] {env : Env} (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 d d' : MachineData} {ly : Layer} {b : LayerBufs}
  {gi : Nat} {g g' : Nat → BitVec 64}

/-- **A group's facts across a leaf that writes nothing**, the loop's ghosts kept. -/
theorem InGroup.same (h : InGroup rt σ0 m0 ly b gi g d) (he : ∀ a, d'.dmem.get? a = d.dmem.get? a)
    (hdf : d'.df = d.df) (hg : ∀ j, j ∈ [22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35] → g' j = g j) :
    InGroup rt σ0 m0 ly b gi g' d' := by
  obtain ⟨⟨hd, ⟨hpos, h23, h24, h25, h28, h29⟩, h35, ⟨σ, hrt, hl, hB, hn0, hal⟩, hgrp⟩, hgi, ⟨h27, h31, h32, h33, h34⟩,
    hrows⟩ := h
  have hs : SameOutside d.dmem d'.dmem (fun _ ↦ False) := fun a _ ↦ he a
  have hk : Kept d.dmem d'.dmem := fun a ha ↦ by rw [he]; exact ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  have g26 : g' 26 = g 26 := hg 26 (by simp)
  refine ⟨⟨hdf.trans hd, ⟨hpos, (hg 23 (by simp)).trans h23, (hg 24 (by simp)).trans h24,
      (hg 25 (by simp)).trans h25, (hg 28 (by simp)).trans h28, (hg 29 (by simp)).trans h29⟩,
      by rw [hg 35 (by simp), h35], ⟨σ, RtOk.write hrt hs hk (fun _ _ hn ↦ by rw [he]; exact hn) fun _ h ↦ h.elim, by rw [g26, hl],
        by rw [g26]; exact hB.kept hk, by rw [g26]; exact hn0, by rw [g26]; exact hal⟩,
      fun i hi ↦ (he _).trans (hgrp i hi)⟩, hgi,
    ⟨(hg 27 (by simp)).trans h27, (hg 31 (by simp)).trans h31, by rw [hg 32 (by simp), h32, g26],
      (hg 33 (by simp)).trans h33, by rw [hg 34 (by simp), h34, g26]⟩, fun i hi ↦ ?_⟩
  rw [g26]
  exact fun t ht ↦ (he _).trans (hrows i hi t ht)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- The state and the runs are apart. -/
theorem Inp.state_ones : Apart (reg m0 .rdi) 104 b.op (16 * ly.ones.length) := by
  have h := I.pairwise
  simp only [preRegs, ProverAsm.Statement.tableRegions, leaveGroupsRodata, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.pairwise_cons] at h
  exact h.2.1 _ List.mem_cons_self

/-- The runs' count fits: `16` bytes each, not wrapping, apart from the state. -/
theorem Inp.len16 : 16 * ly.ones.length < 2 ^ 64 := by
  have hnw := I.ones_at.1
  have hsw := (I.region (state_mem m0 ly b)).1.1
  have hap := I.state_ones
  unfold NoWrap at hnw hsw
  unfold Apart at hap
  simp only at hsw
  omega

/-- **Run `j`'s region** at a cut after a leaf that writes nothing: new (`Fresh2`), read-only, not born. -/
theorem Inp.run_fresh (hS : 256 ≤ S) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hlen : B.rs.length = 7) (hro : 6 ∈ B.ro) (hro25 : ∀ r ∈ [2, 3, 4, 5], r ∈ B.ro) (hborn : 6 ∉ B.born)
    (hstd : StdL B = true) (hb17 : g' 17 = rspOf m0 - BitVec.ofNat 64 256) (hb5 : g' 5 = reg m0 .rdi)
    {j o : Nat} (hj : j < ly.ones.length) (ho : o ≤ 16 * j)
    (hb : (B.regions g')[6]? = some (b.op + BitVec.ofNat 64 (16 * j - o), 16)) :
    Fresh2 m0 d (Out σ0 S m0) B g' 6 := by
  have hnw := I.ones_at.1
  unfold NoWrap at hnw
  have hx : (b.op + BitVec.ofNat 64 (16 * j - o)).toNat = b.op.toNat + (16 * j - o) :=
    toNat_add_ofNat _ _ (by omega)
  have hbyte : ∀ i < 16, b.op + BitVec.ofNat 64 (16 * j - o) + BitVec.ofNat 64 i =
      b.op + BitVec.ofNat 64 (16 * j - o + i) := fun i _ ↦ addr_add _ _ _
  intro r hr x n hxn
  have hr6 : r = 6 := by
    rcases Nat.lt_or_ge r 7 with h | h
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hxn; cases hxn
  subst hr6
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hxn
  obtain ⟨rfl, rfl⟩ := hxn
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [hx]; omega, fun r2 x2 n2 hne hb2 hro2 ↦ ?_,
    fun _ i hi ↦ ?_, fun h ↦ absurd h hborn⟩
  · rw [hbyte i hi]; exact hk.getRt (I.ones_facts (by omega)).2.1 (I.ones_facts (by omega)).1
  · have hro2' : r2 ∉ B.ro := hro2.resolve_left (not_not_intro hro)
    have hr2 : r2 < 6 := by
      have := regions_lt (B := B.toCut) (g' := g') hb2
      omega
    have hregs : (B.regions g')[r2]? = (baseRs[r2]?).map fun p ↦ (g' p.1, p.2) := by
      rw [Cut.regions_get, stdL_rs hstd hr2]
    obtain rfl | rfl | rfl | rfl | rfl | rfl : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 4 ∨ r2 = 5 := by omega
    · rw [hregs] at hb2
      simp only [baseRs] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [hb17]
      exact (I.frame_apart hS (x := (_, 16)) (by simp) fun i hi ↦ by
        rw [hbyte i hi]; exact (I.ones_facts (by omega)).2.2).symm
    · rw [hregs] at hb2
      simp only [baseRs] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [hb5]
      have hap : Apart (reg m0 .rdi) 104 b.op (16 * ly.ones.length) := by
        have h := I.pairwise
        simp only [preRegs, ProverAsm.Statement.tableRegions, leaveGroupsRodata, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.pairwise_cons] at h
        exact h.2.1 _ List.mem_cons_self
      unfold Apart at hap ⊢
      rw [hx]
      omega
    · exact absurd (hro25 2 (by simp)) hro2'
    · exact absurd (hro25 3 (by simp)) hro2'
    · exact absurd (hro25 4 (by simp)) hro2'
    · exact absurd (hro25 5 (by simp)) hro2'
  · rw [hbyte i hi]
    exact I.reg_not_out (ones_mem m0 ly b) (by simp only; omega)

omit I in
/-- The group's facts at `h`. -/
theorem ph_group {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {d : MachineData}
    (h : PH rt σ0 m0 ly b g d) : ∃ gi, InGroup rt σ0 m0 ly b gi g d :=
  let ⟨hB, gi, hgi, hl, hr⟩ := h; ⟨gi, hB, hgi, hl, hr⟩

/-- The ghosts at `h` that the search reads: `16 gi`, the runs' count. -/
theorem Inp.h_ghosts {gi : Nat} {d : MachineData} (hG : InGroup rt σ0 m0 ly b gi g d) :
    (Sym.bin .shl .W64 (.var 27) (.lit 4)).eval (h.envAt k g st.data) = BitVec.ofNat 64 (16 * gi) ∧
      g 25 = BitVec.ofNat 64 ly.ones.length ∧ ly.ones.length < 2 ^ 64 ∧ g 24 = b.op := by
  obtain ⟨⟨-, ⟨-, -, h24, h25, -, -⟩, -⟩, hgi, ⟨h27, -⟩, -⟩ := hG
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hl := I.len16
  exact ⟨shl_eval (n := .var 27) h27 (by decide) (by simp only [Nat.reducePow]; omega), h25, by omega, h24⟩

omit I in
/-- A leaf of `h`'s that writes nothing. -/
theorem h_same {P : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState} {S0 : SState}
    (hA : AtL k S σ0 m0 h P g st)
    (hm : Match (h.envAt k g st.data) S0 st'.data) (hw : writesWithin S0 [] = true) :
    ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
  hm.sameOutside_within hA.wf hw a not_inLim_nil

/-- **One run**: the search's last test, at run `0`. -/
theorem Inp.h_one (hS : 256 ≤ S) (hA : AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (h.envAt k g st.data) wH.S1 st'.data)
    (hc : (SBool.cmp .eq .W64 (.var 25) (.lit 1)).eval (h.envAt k g st.data) = true)
    (hpc : st'.pc = Host.addrOf (k + b6.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 b6 (PB6 rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, hG⟩ := ph_group hA.p
  obtain ⟨h36, h25, hlt, h24⟩ := I.h_ghosts (k := k) (st := st) hG
  set E := h.envAt k g st.data with hE
  have h1 : g 25 = BitVec.ofNat 64 1 := (eq_test (.var 25) 1 hc).mp rfl
  have hlen : ly.ones.length = 1 := by
    rw [h25] at h1
    have := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  have hstd : StdL h = true := by decide
  obtain ⟨h17, h5, -⟩ := stdL_base hA hstd
  have he := h_same hA hm (edgeOk2_within h_b6)
  refine ⟨gOf σH6 (h.envAt k g st.data), rfl,
    hA.next (B := b6) hm hpc (σ := σH6) (p := 6) (lim := []) h_b6
    (I.run_fresh hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) (by decide) (by decide) (by decide)
      h17 h5 (j := 0) (o := 0) (by omega) le_rfl ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
    ⟨gi, 0, hG.same he (hm.df) fun j hj ↦ ?_, h36, ?_, rfl, rfl, ?_⟩⟩
  · show some ((Sym.var 24).eval E, 16) = _
    show some (g 24, 16) = _
    rw [h24, Nat.mul_zero, Nat.zero_sub, BitVec.add_zero]
  · simp only [b6, cut, List.mem_singleton] at hq
    subst hq
    show (Sym.bin .add .W64 (.var 24) (.var 42)).eval _ = _
    rw [add_eval, Env.base_eq (b := (Sym.var 24).eval E) (n := 16) rfl]
    show (Sym.var 24).eval E + (Sym.lit 0).eval E = (Sym.var 24).eval E + BitVec.ofInt 64 0
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hl := hlen ▸ bs_init (l := ly.ones) (16 * gi) (by omega)
    exact hl
  · show (Sym.var 24).eval E = b.op + (Sym.lit 0).eval E
    show g 24 = b.op + BitVec.ofNat 64 0
    rw [h24]; exact (BitVec.add_zero _).symm

/-- **More runs**: the search's first step, from `0` over all the runs. -/
theorem Inp.h_search (hS : 256 ≤ S) (hA : AtL k S σ0 m0 h (PH rt σ0 m0 ly b) g st) {st' : MachineState}
    (hm : Match (h.envAt k g st.data) wH.S2 st'.data)
    (hc1 : (SBool.cmp .eq .W64 (.var 25) (.lit 1)).eval (h.envAt k g st.data) = false)
    (hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 25) (.var 25)) (.lit 0)).eval (h.envAt k g st.data) = false)
    (hpc : st'.pc = Host.addrOf (k + bs.i)) :
    ∃ g', g' 27 = g 27 ∧ AtL k S σ0 m0 bs (PBs rt σ0 m0 ly b) g' st' := by
  obtain ⟨gi, hG⟩ := ph_group hA.p
  obtain ⟨h36, h25, hlt, h24⟩ := I.h_ghosts (k := k) (st := st) hG
  set E := h.envAt k g st.data with hE
  set n := ly.ones.length with hn
  have hn1 : n ≠ 1 := fun h1 ↦ by
    have := (eq_test (.var 25) 1 hc1).mpr (by show g 25 = _; rw [h25, h1])
    cases this
  have hn0 : n ≠ 0 := fun h0 ↦ by
    have := (zero_test (.var 25) hc0).mpr (by show g 25 = _; rw [h25, h0]; rfl)
    cases this
  have hl := I.len16
  have hv25 : (Sym.var 25).eval E = BitVec.ofNat 64 n := h25
  have hhalf : halfS.eval E = BitVec.ofNat 64 (n / 2) := shr1_eval hv25 hlt
  have h42 : (Sym.bin .shl .W64 halfS (.lit 4)).eval E = BitVec.ofNat 64 (16 * (0 + n / 2)) := by
    rw [shl_eval hhalf (by decide) (by simp only [Nat.reducePow]; omega)]
    congr 1
    simp only [Nat.reducePow]
    omega
  have h39 : (runAt (.bin .shl .W64 halfS (.lit 4))).eval E = b.op + BitVec.ofNat 64 (16 * (n / 2) - 0) := by
    rw [runAt, add_eval, h42]
    show g 24 + _ = _
    rw [h24, Nat.zero_add, Nat.sub_zero]
  have hstd : StdL h = true := by decide
  obtain ⟨h17, h5, -⟩ := stdL_base hA hstd
  have he := h_same hA hm (edgeOk2_within h_bs)
  refine ⟨gOf σHs (h.envAt k g st.data), rfl,
    hA.next (B := bs) hm hpc (σ := σHs) (p := 6) (lim := []) h_bs
    (I.run_fresh hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) (by decide) (by decide) (by decide)
      h17 h5 (j := n / 2) (o := 0) (by omega) (Nat.zero_le _) (by rw [← h39]; rfl))
    (fun q hq ↦ ?_) (fun q hq ↦ by cases hq)
    (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) h)) .inr)
    ⟨gi, 0, n, hG.same he (hm.df) fun j hj ↦ ?_, h36, bs_init _ (by omega), by omega, rfl, h25, hhalf,
      by rw [Nat.zero_add]; exact hhalf, h42, ?_⟩⟩
  · simp only [bs, cut, List.mem_singleton] at hq
    subst hq
    show (Sym.bin .add .W64 (.var 24) (.var 42)).eval _ = _
    rw [add_eval, Env.base_eq (b := (runAt (.bin .shl .W64 halfS (.lit 4))).eval E) (n := 16) rfl]
    show (Sym.var 24).eval E + (Sym.bin .shl .W64 halfS (.lit 4)).eval E =
      (runAt (.bin .shl .W64 halfS (.lit 4))).eval E + BitVec.ofInt 64 0
    rw [runAt, add_eval]
    exact (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · show (runAt (.bin .shl .W64 halfS (.lit 4))).eval E = b.op + (Sym.bin .shl .W64 halfS (.lit 4)).eval E
    rw [h39, h42, Nat.sub_zero, Nat.zero_add]

end

end

end ProverAsm.Bus.X64.LeaveGroups
