module

public import ProverAsm.Verifier.X64.WeightsOf.Word
import ProverAsm.Bus.X64.Sret.Prod
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.TableInputs.Scaled.Load

/-!
# `verifier::keccak::weights_of`: a window and its bits

`wh_step`: a window without a bit, or its first bit. `bh_step`, `mt_step`: the bit's index and its power of `x`, reversed. `rt_step`, `md_step`, `sb_step`: the words of the three products and the reversal of
their high words. `rd_step`: the scalar stored, and the next bit, window or word.
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Bus.X64.Sret
open ProverAsm.Bus.X64
open ProverX64V3Clmul.Verifier.KeccakWeightsOf (code)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (add64 sub64 mul64 wordIn_find)
open ProverAsm.Bus.X64.LayoutTables (zero_test esBytes_length)
open ProverAsm.Bus.X64.TableInputs.Scaled (ww_edge)
open NativeRustcVm.Field (clmulLow clmul reduce kmul)

set_option Elab.async false

@[expose] public section

section
variable (wins : Nat → List Window) (words : List E) (len : Nat) (T wp : BitVec 64)

/-- The low words of the three products with the bit's power. -/
def Low [Kraken.Labels] (w i z : Nat) (g : Nat → BitVec 64) : Prop := ∀ env : Env, env.vars = g →
  lo0S.eval env = clmulLow (lw words w 0) (pw wins w i z) ∧ lo1S.eval env = clmulLow (lw words w 1) (pw wins w i z) ∧ lo2S.eval env = clmulLow (lw words w 2) (pw wins w i z)

/-- The high word of the product of `a` and `b`, reversed and one too far left. -/
def rhi (a b : BitVec 64) : BitVec 64 := clmulLow a.reverse b.reverse

/-- The products made. -/
def PD [Kraken.Labels] (w i z : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  PV wins words len T wp w i z g d ∧ Low wins words w i z g ∧ ∀ env : Env, env.vars = g →
    hi0S.eval env = rhi (lw words w 0) (pw wins w i z) ∧ hi1S.eval env = rhi (lw words w 1) (pw wins w i z)

/-- The bytes of two high words swapped. -/
def PS [Kraken.Labels] (w i z : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  PV wins words len T wp w i z g d ∧ Low wins words w i z g ∧ g 75 = bsw (rhi (lw words w 0) (pw wins w i z)) ∧ g 76 = bsw (rhi (lw words w 1) (pw wins w i z))

/-- Reversed. -/
def PE [Kraken.Labels] (w i z : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  PV wins words len T wp w i z g d ∧ Low wins words w i z g ∧ g 80 = (rhi (lw words w 0) (pw wins w i z)).reverse ∧ g 81 = (rhi (lw words w 1) (pw wins w i z)).reverse ∧
    g 82 = g 80 &&& BitVec.ofNat 64 hnib ∧ g 83 = g 81 &&& BitVec.ofNat 64 hnib ∧ g 41 = off (g 29) (24 * ix wins w i z)

end

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : BitVec 64} {f : Label} {wins : Nat → List Window} {N : Nat} {words : List E} {len : Nat}
  {m0 : MachineData} {d d' : DataMem} {g g' : Nat → BitVec 64} {st st' : MachineState} {A B : Cut2} {P P' : (Nat → BitVec 64) → DataMem → Prop} {Sy : SState} {σs : List (Nat × Sym)}
  {lim : List (Nat × Nat × Nat)} {wp : BitVec 64} {w i z : Nat} {env : Env}

omit [Host] in
theorem PB.move (h : PB wins words len T wp w i z g d) (e : ∀ j ∈ bitL, g' j = g j) (ha : ∀ a : Array E, a.size = len → Arr a g d → Arr a g' d') : PB wins words len T wp w i z g' d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.ghost fun j hj ↦ e j (List.mem_append_left _ hj), h2, (e 42 (by decide)).trans h3, h4, (e 46 (by decide)).trans h5, (e 47 (by decide)).trans h6, ha _ accB_size h7⟩

omit [Host] in
theorem PT.move (h : PT wins words len T wp w i z g d) (e : ∀ j ∈ bitL, g' j = g j) (ha : ∀ a : Array E, a.size = len → Arr a g d → Arr a g' d') : PT wins words len T wp w i z g' d' :=
  ⟨h.1.move e ha, (e 48 (by decide)).trans h.2.1, (e 49 (by decide)).trans h.2.2.1, (e 54 (by decide)).trans h.2.2.2⟩

omit [Host] in
theorem PV.move (h : PV wins words len T wp w i z g d) (e : ∀ j ∈ bitL, g' j = g j) (e53 : g' 53 = g 53) (ha : ∀ a : Array E, a.size = len → Arr a g d → Arr a g' d') :
    PV wins words len T wp w i z g' d' := ⟨h.1.move e ha, e53.trans h.2⟩

/-- The bit's index is in the buffer. -/
theorem ix_lt (I : Inp T f wins N words len m0) (h : PB wins words len T wp w i z g d) : ix wins w i z < len ∧ (wn wins w i).toBit + z < 64 := by
  obtain ⟨⟨⟨hw, -⟩, -⟩, hi, -, hz, -⟩ := h
  have hwn : wn wins w i = (wins w)[i] := by rw [wn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨h1, h2⟩ := I.fit w hw (wins w)[i] (List.getElem_mem _)
  rw [ix]
  rw [hwn] at hz ⊢
  omega

/-- **The cut of a bit.** -/
theorem tgtB (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (h1 : B.rs = rs0 ++ [(42, 32)]) (h2 : B.ro = roL ++ [13]) (h3 : B.born = [])
    (h4 : B.bounds = alignW) (h5 : B.aliases = []) (hP : ∀ g d, P g d → ∃ z, PB wins words len T (reg m0 .rdx) w i z g d) :
    ∀ g σ d, Bases g → g 17 = base fsz m0 → Held rt S 24 σ0 m0 (blk len g) σ d → P g d.dmem → Tgt k S 24 σ0 m0 B g (blk len g) P d := fun g _ d b e _ h ↦ by
  obtain ⟨z, h'⟩ := hP g d.dmem h
  exact tgtW C I h1 h2 h3 h4 h5 b e h'.1.1.1 h'.2.1 h'.2.2.1 h

theorem offT (h : env.base 13 = off T (64 * w + 32 * i)) : (Sym.ptr 13 32).eval env = off T (64 * w + 32 * (i + 1)) := by
  show env.base 13 + BitVec.ofInt 64 32 = _
  rw [h, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, show off T (64 * w + 32 * i) + BitVec.ofNat 64 32 = T + BitVec.ofNat 64 (64 * w + 32 * i + 32) from add_ofNat _ _ _]
  rfl

/-- **The test of the last window.** -/
theorem last_win (I : Inp T f wins N words len m0) (hw : w < words.length) (hi : i < (wins w).length) (hb : env.base 13 = off T (64 * w + 32 * i))
    (h45 : env.vars 45 = off T (64 * w + 32 * (wins w).length)) {c : Bool} (h : (SBool.cmp .eq .W64 (.ptr 13 32) (.var 45)).eval env = c) : c = true ↔ i + 1 = (wins w).length := by
  have h2 := (I.table.1.2 w (by have := I.count.2.2; omega)).1
  have hnw := I.table.1.1
  have hN := I.count.2.2
  rw [eq_test h, offT hb, show (Sym.var 45).eval env = env.vars 45 from rfl, h45]
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [e]⟩
  have e1 := congrArg (fun x ↦ x - T) e
  simp only [off, BitVec.add_comm T, BitVec.add_sub_cancel] at e1
  have hb1 : 64 * w + 32 * (wins w).length < 2 ^ 64 := by unfold NoWrap at hnw; omega
  have := (ofNat_inj (by omega) hb1).mp e1
  omega

/-- **After the window `i`**: the next one, or the word is done. -/
theorem next_win (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (hb : Bases g) (hA : AtS k rt S fsz 24 σ0 m0 A (blk len) P g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hM : Mw wins words T (reg m0 .rdx) w g) (hi : i < (wins w).length) (hb13 : (A.envAt k g st.data).base 13 = off T (64 * w + 32 * i))
    (ha : Arr (accN wins words len w (i + 1)) g st'.data.dmem) {c : Bool} (hc : (SBool.cmp .eq .W64 (.ptr 13 32) (.var 45)).eval (A.envAt k g st.data) = c)
    (hN : c = true → st'.pc = Host.addrOf (k + nx.i)) (hW : c = false → st'.pc = Host.addrOf (k + wh.i))
    (hokN : edgeOk2 [] A nx 2 Sy lim = true) (hckN : edgeCk fsz 24 A nx lim = true) (hokW : edgeOk2 σWn A wh 2 Sy lim = true) (hckW : edgeCk fsz 24 A wh lim = true) :
    (∃ g', AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g' st') ∨ ∃ g', AtS k rt S fsz 24 σ0 m0 wh (blk len) (PW wins words len T (reg m0 .rdx) w (i + 1)) g' st' := by
  have ht := last_win I hM.1.1 hi hb13 hM.2.2.1 hc
  cases c with
  | true =>
    have he := ht.mp rfl
    refine .inl ⟨_, edgeB C hb hA hm (hN rfl) hokN hckN (fun _ _ ↦ rfl) (fun _ _ _ b e _ h ↦ tgtF C I rfl rfl rfl rfl rfl b e h) ⟨hM.1, ?_⟩⟩
    rw [← accN_last (i := i + 1) (by omega)]
    exact ha.ghost rfl
  | false =>
    have he : i + 1 ≠ (wins w).length := fun h ↦ absurd (ht.mpr h) (by decide)
    have hs : sameLow σWn := by unfold sameLow; decide +kernel
    have hk : keepsL σWn winL = true := by decide +kernel
    exact .inr ⟨_, edgeB C hb hA hm (hW rfl) hokW hckW hs (fun _ _ _ b e _ h ↦ tgtW C I rfl rfl rfl rfl rfl b e h.1.1.1 h.2.1 h.2.2.1 h)
      ⟨hM.ghost (ghosts hk), by omega, offT hb13, ha.ghost (gOf_low hs (by decide))⟩⟩

/-- **A window**: without a bit, or its first bit. -/
theorem wh_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 wh (blk len) (PW wins words len T (reg m0 .rdx) w i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtS k rt S fsz 24 σ0 m0 bh (blk len) (PB wins words len T (reg m0 .rdx) w i 0) g' st') ∨
      (∃ g', AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g' st') ∨
      ∃ g', AtS k rt S fsz 24 σ0 m0 wh (blk len) (PW wins words len T (reg m0 .rdx) w (i + 1)) g' st') st := by
  have hb := bases hA (rs := [(42, 32)]) rfl rfl
  obtain ⟨σ, H, -, hM, hi, h42, ha⟩ := id hA.p
  have hb13 : (wh.envAt k g st.data).base 13 = off T (64 * w + 32 * i) := (Env.base_eq (b := g 42) (n := 32) rfl).trans h42
  have hl := (win_load (env := wh.envAt k g st.data) C I H rfl hM.1.1 hi hb13).2.2.1
  have hwn : wn wins w i = (wins w)[i] := by rw [wn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hfit := I.fit w hM.1.1 (wins w)[i] (List.getElem_mem _)
  have hz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 13 16 8) (.load 13 16 8)) (.lit 0)).eval (wh.envAt k g st.data) = c → (c = true ↔ (wn wins w i).len = 0) := fun h ↦ by
    rw [zero_test _ h, show (Sym.load 13 16 8).eval (wh.envAt k g st.data) = _ from hl, ofNat_eq_zero (by rw [hwn]; omega)]
  have h0 : (wn wins w i).len = 0 → ∀ {Sy : SState} {st' : MachineState}, Match (wh.envAt k g st.data) Sy st'.data → writesWithin Sy dirt = true →
      Arr (accN wins words len w (i + 1)) g st'.data.dmem := fun h0 _ _ hm hw ↦ by
    rw [← accB_last (z := 0) hi (by rw [show (wins w).getD i default = wn wins w i from rfl, h0]) (Nat.zero_le _), accB_zero]
    exact arr_leaf C hA lmW.2.2.2.2.1 rfl hw hm accN_size ha rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wWh ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (.inr (next_win C I hb hA hm hM hi hb13 (h0 ((hz hc.2.1).mp rfl) hm (ww_edge okWhN)) hc.1 (fun _ ↦ hpc) (fun h ↦ nomatch h) okWhN ckW.2.2.2.2.1 okWhW ckW.2.2.2.2.2.1))
  · exact .done _ (.inr (next_win C I hb hA hm hM hi hb13 (h0 ((hz hc.2.1).mp rfl) hm (ww_edge okWhN)) hc.1 (fun h ↦ nomatch h) (fun _ ↦ hpc) okWhN ckW.2.2.2.2.1 okWhW ckW.2.2.2.2.2.1))
  · have hne : 0 < (wn wins w i).len := Nat.pos_of_ne_zero fun h ↦ absurd ((hz hc.1).mpr h) (by decide)
    have hs : sameLow σWb := by unfold sameLow; decide +kernel
    have hk : keepsL σWb (winL ++ [42]) = true := by decide +kernel
    have hg := ghosts (k := k) (A := wh) (g := g) (st := st) hk
    refine .done _ (.inl ⟨_, edgeB C hb hA hm hpc okWhB ckW.2.2.2.2.2.2.1 hs (tgtB C I rfl rfl rfl rfl rfl fun _ _ h ↦ ⟨0, h⟩)
      ⟨hM.ghost fun j hj ↦ hg j (List.mem_append_left _ hj), hi, (hg 42 (by decide)).trans h42, hne, rfl, hl, ?_⟩⟩)
    rw [accB_zero]
    exact arr_leaf C hA lmW.2.2.2.2.1 rfl (ww_edge okWhB) hm accN_size ha (gOf_low hs (by decide))

/-- **The bit's index, in the buffer**, and its power. -/
theorem bh_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 bh (blk len) (PB wins words len T (reg m0 .rdx) w i z) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 mt (blk len) (PT wins words len T (reg m0 .rdx) w i z) g' st') st := by
  have hb := bases hA (rs := [(42, 32)]) rfl rfl
  obtain ⟨σ, H, -, hB⟩ := id hA.p
  obtain ⟨hlt, h64⟩ := ix_lt I hB
  obtain ⟨hM, hi, h42, hz, h46, h47, ha⟩ := id hB
  have hlen := I.length.2.2.2
  have hb13 : (bh.envAt k g st.data).base 13 = off T (64 * w + 32 * i) := (Env.base_eq (b := g 42) (n := 32) rfl).trans h42
  obtain ⟨l0, l8, -, l24⟩ := win_load (env := bh.envAt k g st.data) C I H rfl hM.1.1 hi hb13
  have hix : ixS.eval (bh.envAt k g st.data) = BitVec.ofNat 64 (ix wins w i z) := by
    show BinOp.apply .add .W64 (g 46) (BinOp.apply .add .W64 ((bh.envAt k g st.data).load 13 8 8) (BinOp.apply .shl .W64 ((bh.envAt k g st.data).load 13 0 8) (BitVec.ofNat 64 6))) = _
    rw [add64, add64, Lin.shl_apply _ (by decide), l0, l8, h46]
    unfold ix at hlt ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have g8 : g 8 = BitVec.ofNat 64 len := (hA.fixed.regs .r8).trans I.length.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBh ⟨rfl, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have h1 : (SBool.not (.cmp .ult .W64 ixS (.var 8))).eval (bh.envAt k g st.data) = true := hc.1
    have h2 : (SBool.cmp .ult .W64 ixS (.var 8)).eval (bh.envAt k g st.data) = true := by
      show CmpOp.apply .ult .W64 (ixS.eval _) (g 8) = true
      rw [hix, g8]
      simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
      omega
    rw [show (SBool.not (.cmp .ult .W64 ixS (.var 8))).eval (bh.envAt k g st.data) = !(SBool.cmp .ult .W64 ixS (.var 8)).eval (bh.envAt k g st.data) from rfl, h2] at h1
    cases h1
  · have hs : sameLow (σBh wBh.S1) := gBh.1
    have hk : keepsL (σBh wBh.S1) (winL ++ [29, 42, 46, 47]) = true := gBh.2
    have hg := ghosts (k := k) (A := bh) (g := g) (st := st) hk
    obtain ⟨r1, r2, r3⟩ := bh_regs
    refine .done _ ⟨_, edgeB C hb hA hm hpc okBh ckW.2.2.2.2.2.2.2.1 hs (tgtB C I rfl rfl rfl rfl rfl fun _ _ h ↦ ⟨z, h.1⟩)
      ⟨⟨hM.ghost fun j hj ↦ hg j (List.mem_append_left _ hj), hi, (hg 42 (by decide)).trans h42, hz, (hg 46 (by decide)).trans h46, (hg 47 (by decide)).trans h47,
        arr_leaf C hA lmW.2.2.2.2.2.1 rfl (ww_edge okBh) hm accB_size ha (gOf_low hs (by decide))⟩, ?_, ?_, ?_⟩⟩
    · show ((wBh.S1.reg .rax).getD (.lit 0)).eval _ = _
      rw [r2]
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BinOp.apply .add .W32 ((bh.envAt k g st.data).load 13 24 4) (g 46)) = _
      have e : BinOp.apply .add .W32 ((bh.envAt k g st.data).load 13 24 4) (g 46) = BitVec.ofNat 64 ((wn wins w i).toBit + z) := by
        rw [l24, h46]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [e, Lin.shl_apply _ h64, pw]
      apply BitVec.eq_of_toNat_eq
      simp only [UInt64.toBitVec_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_umod, BitVec.shiftLeft_eq', UInt64.toBitVec_ofNat, UInt64.toNat_toBitVec, Nat.toUInt64]
      simp [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (show (wn wins w i).toBit + z < 18446744073709551616 by omega)]
    · show ((wBh.S1.reg .rdi).getD (.lit 0)).eval _ = _
      rw [r1, hix]
    · show (frameW wBh.S1 40).eval _ = _
      rw [r3]
      show BinOp.apply .add .W64 (g 46) (BitVec.ofNat 64 1) = _
      rw [add64, h46, ← BitVec.ofNat_add]

/-- **The power reversed.** -/
theorem mt_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 mt (blk len) (PT wins words len T (reg m0 .rdx) w i z) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 WeightsOf.rt (blk len) (PV wins words len T (reg m0 .rdx) w i z) g' st') st := by
  have hb := bases hA (rs := [(42, 32)]) rfl rfl
  obtain ⟨σ, H, -, hT⟩ := id hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMt ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hs : sameLow (σMt wMt.S0) := gMt.1
  have hk : keepsL (σMt wMt.S0) bitL = true := gMt.2
  refine .done _ ⟨_, edgeB C hb hA hm hpc okMt ckW.2.2.2.2.2.2.2.2.1 hs (tgtB C I rfl rfl rfl rfl rfl fun _ _ h ↦ ⟨z, h.1.1⟩)
    ⟨hT.move (ghosts hk) fun a hsz h ↦ arr_leaf C hA lmW.2.2.2.2.2.2.1 rfl (ww_edge okMt) hm hsz h (gOf_low hs (by decide)), ?_⟩⟩
  show ((wMt.S0.reg .r14).getD (.lit 0)).eval _ = _
  rw [eval_checkN mt_checks, Lin.eval_revS]
  exact congrArg BitVec.reverse hT.2.1

omit [Host] in
theorem low_eval [Kraken.Labels] (a b : Nat) : (Lin.clmulLowS (.var a) (.var b)).eval env = clmulLow (env.vars a) (env.vars b) := Lin.eval_clmulLowS env _ _

/-- **A word of the next cut's ghosts** is the word with the edge's values. -/
theorem eval_edge {env' : Env} (hv : env'.vars = gOf σs env) {s : Sym} (h : onlyVars s = true) : s.eval env' = (σS σs s).eval env := (eval_σS (fun j ↦ by rw [hv]; rfl) h).symm

/-- **The words of the products.** -/
theorem rt_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 WeightsOf.rt (blk len) (PV wins words len T (reg m0 .rdx) w i z) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 md (blk len) (PD wins words len T (reg m0 .rdx) w i z) g' st') st := by
  have hb := bases hA (rs := [(42, 32)]) rfl rfl
  obtain ⟨σ, H, -, hV⟩ := id hA.p
  obtain ⟨⟨⟨⟨-, ⟨g30, g31, g34⟩, -, g50, g51, g52, g55⟩, -⟩, g48, -⟩, g53⟩ := id hV
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRt ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hs : sameLow (σRt wRt.S0) := gRt.1
  have hk : keepsL (σRt wRt.S0) (bitL ++ [53]) = true := gRt.2
  have hg := ghosts (k := k) (A := WeightsOf.rt) (g := g) (st := st) hk
  obtain ⟨c1, c2, c3, c4, c5⟩ := md_checks
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := ovS
  have v30 : (WeightsOf.rt.envAt k g st.data).vars 30 = lw words w 0 := g30
  have v31 : (WeightsOf.rt.envAt k g st.data).vars 31 = lw words w 1 := g31
  have v34 : (WeightsOf.rt.envAt k g st.data).vars 34 = lw words w 2 := g34
  have v48 : (WeightsOf.rt.envAt k g st.data).vars 48 = pw wins w i z := g48
  have v50 : (WeightsOf.rt.envAt k g st.data).vars 50 = (lw words w 0).reverse := g50
  have v51 : (WeightsOf.rt.envAt k g st.data).vars 51 = (lw words w 1).reverse := g51
  have v53 : (WeightsOf.rt.envAt k g st.data).vars 53 = (pw wins w i z).reverse := g53
  refine .done _ ⟨_, edgeB C hb hA hm hpc okRt ckW.2.2.2.2.2.2.2.2.2.1 hs (tgtB C I rfl rfl rfl rfl rfl fun _ _ h ↦ ⟨z, h.1.1.1⟩)
    ⟨hV.move (fun j hj ↦ hg j (List.mem_append_left _ hj)) (hg 53 (by decide)) fun a hsz h ↦ arr_leaf C hA lmW.2.2.2.2.2.2.2.1 rfl (ww_edge okRt) hm hsz h (gOf_low hs (by decide)),
      fun env' hv ↦ ⟨?_, ?_, ?_⟩, fun env' hv ↦ ⟨?_, ?_⟩⟩⟩
  · rw [eval_edge hv o1, eval_checkN c3, low_eval, v30, v48]
  · rw [eval_edge hv o2, ← eval_σS (σ := sub55) (env := WeightsOf.rt.envAt k g st.data) (env' := WeightsOf.rt.envAt k g st.data) (fun j ↦ ?_) o6, eval_checkN c4, low_eval, v31, v48]
    by_cases h : j = 55
    · subst h
      show g 55 = g 31
      rw [g55, g31]
    · have : sub55.lookup j = none := by simp [sub55, List.lookup, beq_false_of_ne h]
      rw [this]
      rfl
  · rw [eval_edge hv o3, eval_checkN c5, low_eval, v34, v48]
  · rw [eval_edge hv o4, eval_checkN c1, low_eval, v50, v53, rhi]
  · rw [eval_edge hv o5, eval_checkN c2, low_eval, v51, v53, rhi]

/-- The low words across an edge that keeps their ghosts. -/
theorem Low.edge (h : Low wins words w i z g) {env : Env} (hv : env.vars = g) (h0 : σS σs lo0S = lo0S ∧ σS σs lo1S = lo1S ∧ σS σs lo2S = lo2S) : Low wins words w i z (gOf σs env) := fun env' hv' ↦ by
  obtain ⟨o1, o2, o3, -⟩ := ovS
  rw [eval_edge hv' o1, eval_edge hv' o2, eval_edge hv' o3, h0.1, h0.2.1, h0.2.2]
  exact h env hv

/-- **The bytes of two high words swapped.** -/
theorem md_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 md (blk len) (PD wins words len T (reg m0 .rdx) w i z) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 sb (blk len) (PS wins words len T (reg m0 .rdx) w i z) g' st') st := by
  have hb := bases hA (rs := [(42, 32)]) rfl rfl
  obtain ⟨σ, H, -, hV, hlo, hhi⟩ := id hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMd ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hs : sameLow (σMd wMd.S0) := gMd.1
  have hk : keepsL (σMd wMd.S0) (bitL ++ [53]) = true := gMd.2
  have hg := ghosts (k := k) (A := md) (g := g) (st := st) hk
  obtain ⟨e0, e1⟩ := sb_lanes
  obtain ⟨hh0, hh1⟩ := hhi (md.envAt k g st.data) rfl
  have key : ∀ {a b j : Nat} {x : BitVec 64}, (vlaneAt (ProverAsm.Bus.X64.LayoutTables.Clmul.swapL (.var 60) (.var 61)) j).eval (md.envAt k g st.data) = bsw (g a) →
      (vlaneAt (ProverAsm.Bus.X64.LayoutTables.Clmul.swapL (.var 62) (.var 63)) j).eval (md.envAt k g st.data) = bsw (g b) →
      (orS (.var a) (an b m8)).eval (md.envAt k g st.data) = x → (swpS j).eval (md.envAt k g st.data) = bsw x := fun {a b j x} h1 h2 h3 ↦ by
    have or64 : ∀ u v : BitVec 64, BinOp.apply .or .W64 u v = u ||| v := fun u v ↦ by simp only [BinOp.apply, low_W64, ext_W64]
    have and64 : ∀ u v : BitVec 64, BinOp.apply .and .W64 u v = u &&& v := fun u v ↦ by simp only [BinOp.apply, low_W64, ext_W64]
    rw [← h3]
    show BinOp.apply .or .W64 ((vlaneAt _ j).eval _) (BinOp.apply .and .W64 ((vlaneAt _ j).eval _) (BitVec.ofNat 64 m8)) = bsw (BinOp.apply .or .W64 (g a) (BinOp.apply .and .W64 (g b) (BitVec.ofNat 64 m8)))
    rw [h1, h2, or64, and64, or64, and64]
    exact bsw_mask _ _
  have s1 := eval_swapL (env := md.envAt k g st.data) (.var 60) (.var 61)
  have s2 := eval_swapL (env := md.envAt k g st.data) (.var 62) (.var 63)
  refine .done _ ⟨_, edgeB C hb hA hm hpc okMd ckW.2.2.2.2.2.2.2.2.2.2.1 hs (tgtB C I rfl rfl rfl rfl rfl fun _ _ h ↦ ⟨z, h.1.1.1⟩)
    ⟨hV.move (fun j hj ↦ hg j (List.mem_append_left _ hj)) (hg 53 (by decide)) fun a hsz h ↦ arr_leaf C hA lmW.2.2.2.2.2.2.2.2.1 rfl (ww_edge okMd) hm hsz h (gOf_low hs (by decide)),
      hlo.edge rfl keepMd, ?_, ?_⟩⟩
  · show (BalanceCallees.FoldHalves.laneOf wMd.S0 .mm2 0).eval _ = _
    rw [e0]
    exact key (a := 60) (b := 62) s1.1 s2.1 hh0
  · show (BalanceCallees.FoldHalves.laneOf wMd.S0 .mm2 1).eval _ = _
    rw [e1]
    exact key (a := 61) (b := 63) s1.2 s2.2 hh1

theorem outS_eval (h29 : env.vars 29 = g 29) {n : Nat} (h49 : env.vars 49 = BitVec.ofNat 64 n) : outS.eval env = off (g 29) (24 * n) := by
  show BinOp.apply .add .W64 (env.vars 29) ((Sym.bin .mul .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 8)).eval env) = _
  rw [mul3 (env := env) (s := .var 49) h49, add64, h29]

/-- **Two high words reversed.** -/
theorem sb_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 sb (blk len) (PS wins words len T (reg m0 .rdx) w i z) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 rd (blk len) (PE wins words len T (reg m0 .rdx) w i z) g' st') st := by
  have hb := bases hA (rs := [(42, 32)]) rfl rfl
  obtain ⟨σ, H, -, hV, hlo, h75, h76⟩ := id hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSb ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hs : sameLow σSb := by unfold sameLow; decide +kernel
  have hk : keepsL σSb (bitL ++ [53]) = true := by decide +kernel
  have hg := ghosts (k := k) (A := sb) (g := g) (st := st) hk
  obtain ⟨r1, r2, r3, r4⟩ := eval_revN (env := sb.envAt k g st.data) (a := .var 75) (b := .var 76) h75 h76
  refine .done _ ⟨_, edgeB C hb hA hm hpc okSb ckW.2.2.2.2.2.2.2.2.2.2.2.1 hs (fun g' σ' d' b e H' h ↦ ?_)
    ⟨hV.move (fun j hj ↦ hg j (List.mem_append_left _ hj)) (hg 53 (by decide)) fun a hsz h ↦ arr_leaf C hA lmW.2.2.2.2.2.2.2.2.2.1 rfl (ww_edge okSb) hm hsz h (gOf_low hs (by decide)),
      hlo.edge rfl keepSb, r1, r2, r3.trans (by rw [← r1]; rfl), r4.trans (by rw [← r2]; rfl), ?_⟩⟩
  · obtain ⟨hV', -, -, -, -, -, h41⟩ := id h
    have hB := hV'.1.1
    have hlt := (ix_lt I hB).1
    have hnw := blk_nw H'
    have h2w := (I.table.1.2 w (by have := I.count.2.2; have := hB.1.1.1; omega)).1
    have hwl := hB.1.1.1
    have hil := hB.2.1
    have hN := I.count.2.2
    refine tgt_of C (rs := [(42, 32), (41, 24)]) (ro := [13]) (born := [14]) rfl rfl rfl rfl b e I.aligned (by simp) (fun j q hq ↦ ?_) (fun q hq ↦ ?_) h
    · match j, hq with
      | 0, hq =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        simp only [hB.2.2.1]
        exact ⟨by decide, noWrap_sub I.table.1.1 (by decide) (by omega), .inl ⟨by simp, by simp, fun t ht ↦ by
          rw [show off T (64 * w + 32 * i) + BitVec.ofNat 64 t = T + BitVec.ofNat 64 (64 * w + 32 * i + t) from add_ofNat _ _ _]; exact rd_win C (by omega)⟩⟩
      | 1, hq =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hq
        subst hq
        simp only [h41]
        exact ⟨by decide, noWrap_sub hnw (by decide) (by omega), .inr ⟨by simp, fun t ht ↦ by
          rw [show off (g' 29) (24 * ix wins w i z) + BitVec.ofNat 64 t = g' 29 + BitVec.ofNat 64 (24 * ix wins w i z + t) from add_ofNat _ _ _]; exact in_blk (by omega)⟩⟩
    · rw [show rd.aliases = [(outS, 14, 0)] from rfl, List.mem_singleton] at hq
      subst hq
      show outS.eval (rd.envAt k g' d') = (rd.envAt k g' d').base 14 + BitVec.ofInt 64 0
      rw [outS_eval (g := g') rfl hV'.1.2.2.1, show (rd.envAt k g' d').base 14 = g' 41 from Env.base_eq (n := 24) rfl, h41, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show outS.eval _ = _
    rw [outS_eval (g := g) rfl hV.1.2.2.1]
    rfl

/-! ## The scalar stored -/

/-- **The product of a limb**, from its low word and its high word reversed and shifted. -/
theorem newS_eval {old lo hi : Sym} {o a b : BitVec 64} (ho : old.eval env = o) (hl : lo.eval env = clmulLow a b) (hh : hi.eval env = (rhi a b).reverse) :
    (newS old lo hi).eval env = o ^^^ kmul a b := by
  have h : (Sym.bin .shr .W64 hi (.lit 1)).eval env = (clmul a b).2 := by
    show BinOp.apply .shr .W64 (hi.eval env) (BitVec.ofNat 64 1) = _
    rw [Lin.shr_apply _ (show 1 < 64 by decide), hh]
    rfl
  show BinOp.apply .xor .W64 (old.eval env) ((Lin.reduceShortS lo (.bin .shr .W64 hi (.lit 1))).eval env) = _
  rw [LayoutTables.eval_redS env _ _ (by rw [h]; exact LayoutTables.EMul.clmul_high63 _ _), h, hl, ho, Lin.xor_apply]
  rfl

omit [Host] in
/-- **One scalar of a buffer changed.** -/
theorem esAt_modify {p : BitVec 64} {a : Array E} {n : Nat} {φ : E → E} (h : EsAt d p a.toList) (hn : n < a.size)
    (hk : ∀ t, t < 24 * n ∨ 24 * n + 24 ≤ t → t < 24 * a.size → d'.get? (p + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) (hx : EsAt d' (p + BitVec.ofNat 64 (24 * n)) [φ a[n]]) :
    EsAt d' p (a.modify n φ).toList := by
  refine ⟨by have := h.1; simpa using this, fun t ht ↦ ?_⟩
  have ht' : t < 24 * a.size := by rw [esBytes_length, Array.length_toList, Array.size_modify] at ht; exact ht
  obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 24 ∧ t = 24 * q + b := ⟨t / 24, t % 24, Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  have hq : q < a.size := by omega
  rw [BalanceCallees.FoldHalves.flatMap_toBytes_getElem _ (by simpa using hq) hb]
  by_cases e : q = n
  · subst e
    have := hx.2 b (by rw [esBytes_length]; simpa using hb)
    rw [add_ofNat] at this
    rw [this]
    simp
  · rw [hk _ (by omega) ht', h.2 _ (by rw [esBytes_length]; simpa using ht'), BalanceCallees.FoldHalves.flatMap_toBytes_getElem _ (by simpa using hq) hb]
    simp [Ne.symm e]

/-- **The scalar that the code stores.** -/
theorem rd_scalar (h : PE wins words len T wp w i z g d) (hv : env.vars = g) {a : E} (hl : ∀ j : Fin 3, env.load 14 (8 * j.val) 8 = (a.limb j).lane.toBitVec) (j : Fin 3) :
    (outW wRd.S0 (8 * j.val)).eval env = ((a + words.getD w 0 * ofK (K.ofLane ((1 : UInt64) <<< ((wn wins w i).toBit + z).toUInt64))).limb j).lane.toBitVec := by
  obtain ⟨⟨⟨⟨⟨-, -, -, -, -, g52, -⟩, -⟩, -⟩, g53⟩, hlo, h80, h81, h82, h83, -⟩ := h
  obtain ⟨l0, l1, l2⟩ := hlo env hv
  have hs : ∀ s : Sym, (σS sub82 s).eval env = s.eval env := eval_σS_same fun j ↦ by
    by_cases e : j = 82
    · subst e
      show BinOp.apply .and .W64 (env.vars 80) (BitVec.ofNat 64 hnib) = _
      rw [hv, h82]
      simp only [BinOp.apply, low_W64, ext_W64]
    · by_cases e' : j = 83
      · subst e'
        show BinOp.apply .and .W64 (env.vars 81) (BitVec.ofNat 64 hnib) = _
        rw [hv, h83]
        simp only [BinOp.apply, low_W64, ext_W64]
      · have : sub82.lookup j = none := by simp [sub82, List.lookup, beq_false_of_ne e, beq_false_of_ne e']
        rw [this]
        rfl
  rw [limb_step]
  match j with
  | 0 =>
    rw [← hs, show 8 * (0 : Fin 3).val = 0 from rfl, eval_checkN rd_checks0]
    exact newS_eval (hl 0) l0 ((congrFun hv 80).trans h80)
  | 1 =>
    rw [← hs, show 8 * (1 : Fin 3).val = 8 from rfl, eval_checkN rd_checks1]
    exact newS_eval (hl 1) l1 ((congrFun hv 81).trans h81)
  | 2 =>
    rw [← hs, show 8 * (2 : Fin 3).val = 16 from rfl, eval_checkN rd_checks2]
    refine newS_eval (hl 2) l2 ?_
    rw [Lin.eval_revS, low_eval, hv, g52, g53]
    rfl

/-- **The scalar stored**: the next bit, the next window or the word is done. -/
theorem rd_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 rd (blk len) (PE wins words len T (reg m0 .rdx) w i z) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtS k rt S fsz 24 σ0 m0 bh (blk len) (PB wins words len T (reg m0 .rdx) w i (z + 1)) g' st' ∧ z + 1 < (wn wins w i).len) ∨
      (∃ g', AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g' st') ∨
      ∃ g', AtS k rt S fsz 24 σ0 m0 wh (blk len) (PW wins words len T (reg m0 .rdx) w (i + 1)) g' st') st := by
  have hb := bases hA (rs := [(42, 32), (41, 24)]) rfl rfl
  obtain ⟨σ, H, -, hE⟩ := id hA.p
  have h41 := hE.2.2.2.2.2.2
  have hB := hE.1.1.1
  have g54 := hE.1.1.2.2.2
  obtain ⟨hM, hi, h42, hz, h46, h47, ha⟩ := id hB
  have hlt := (ix_lt I hB).1
  have hnw := blk_nw H
  have hlen := I.length.2.2.2
  have hwn : wn wins w i = (wins w)[i] := by rw [wn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hfit := I.fit w hM.1.1 (wins w)[i] (List.getElem_mem _)
  have hr14 : (rd.envAt k g st.data).regions[14]? = some (off (g 29) (24 * ix wins w i z), 24) := by rw [← h41]; rfl
  have hb13 : (rd.envAt k g st.data).base 13 = off T (64 * w + 32 * i) := (Env.base_eq (b := g 42) (n := 32) rfl).trans h42
  have hsz : ix wins w i z < (accB wins words len w i z).size := by rw [accB_size]; exact hlt
  have hold : EsAt st.data.dmem (off (g 29) (24 * ix wins w i z)) [(accB wins words len w i z)[ix wins w i z]] := by
    have := BalanceCallees.FoldHalves.esAt_get ha.2.2 (i := ix wins w i z) (by simpa using hsz)
    simpa using this
  have hnew := rd_scalar hE (env := rd.envAt k g st.data) rfl (LayoutTables.load_limb (Env.base_eq hr14) hold)
  have hmem : ∀ {Sy : SState} {st' : MachineState}, writesWithin Sy [(14, 0, 24), (0, 0, 624)] = true → storedW Sy 14 0 [outW wRd.S0 0, outW wRd.S0 8, outW wRd.S0 16] = true →
      Match (rd.envAt k g st.data) Sy st'.data → Arr (accB wins words len w i (z + 1)) g st'.data.dmem := fun hw hs hm ↦ by
    refine ⟨ha.1, ha.2.1, ?_⟩
    rw [accB_succ]
    refine esAt_modify (n := ix wins w i z) ha.2.2 hsz (fun t ht ht' ↦ kept_before C hA lmW.2.2.2.2.2.2.2.2.2.2 (r := 14) (n := 24) rfl hr14 (by omega) hw hm (by omega) (by rw [accB_size] at ht'; exact ht')) ?_
    refine LayoutTables.esAt_of_limbs (noWrap_sub hnw (by decide) (by omega)) fun j ↦ ?_
    have u := word_leaf hm (j := j.val) (w := outW wRd.S0 (8 * j.val)) hr14 hs (by match j with | 0 => rfl | 1 => rfl | 2 => rfl) (by omega)
    rw [hnew j, Nat.zero_add] at u
    exact u
  have hl : ∀ {c : Bool}, (SBool.not (.cmp .eq .W64 (.var 47) (.var 54))).eval (rd.envAt k g st.data) = c → (c = false ↔ z + 1 = (wn wins w i).len) := fun h ↦ by
    rw [ne_test h]
    show g 47 = g 54 ↔ _
    rw [h47, g54, ofNat_inj (by rw [hwn]; omega) (by rw [hwn] at hz; omega)]
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRd ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne : z + 1 ≠ (wn wins w i).len := fun h ↦ absurd ((hl hc.1).mpr h) (by decide)
    have hs : sameLow σRdB := by unfold sameLow; decide +kernel
    have hk : keepsL σRdB (winL ++ [42, 47]) = true := by decide +kernel
    have hg := ghosts (k := k) (A := rd) (g := g) (st := st) hk
    exact .done _ (.inl ⟨_, edgeB C hb hA hm hpc okRdB ckW.2.2.2.2.2.2.2.2.2.2.2.2.1 hs (tgtB C I rfl rfl rfl rfl rfl fun _ _ h ↦ ⟨z + 1, h⟩)
      ⟨hM.ghost fun j hj ↦ hg j (List.mem_append_left _ hj), hi, (hg 42 (by decide)).trans h42, by omega, g54, (hg 47 (by decide)).trans h47,
        (hmem (ww_edge okRdB) stRd.1 hm).ghost (gOf_low hs (by decide))⟩, by omega⟩)
  · have he := (hl hc.2.1).mp rfl
    have hx := hmem (ww_edge okRdN) stRd.2 hm
    rw [he, show (wn wins w i).len = ((wins w).getD i default).len from rfl, accB_last hi le_rfl le_rfl] at hx
    exact .done _ (.inr (next_win C I hb hA hm hM hi hb13 hx hc.1 (fun _ ↦ hpc) (fun h ↦ nomatch h) okRdN ckW.2.2.2.2.2.2.2.2.2.2.2.2.2.1 okRdW ckW.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
  · have he := (hl hc.2.1).mp rfl
    have hx := hmem (ww_edge okRdN) stRd.2 hm
    rw [he, show (wn wins w i).len = ((wins w).getD i default).len from rfl, accB_last hi le_rfl le_rfl] at hx
    exact .done _ (.inr (next_win C I hb hA hm hM hi hb13 hx hc.1 (fun h ↦ nomatch h) (fun _ ↦ hpc) okRdN ckW.2.2.2.2.2.2.2.2.2.2.2.2.2.1 okRdW ckW.2.2.2.2.2.2.2.2.2.2.2.2.2.2))

end

end ProverAsm.Verifier.X64.WeightsOf
