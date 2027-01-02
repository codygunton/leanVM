module

public import ProverAsm.Verifier.X64.WeightsOf.Facts
import ProverAsm.Bus.X64.Sret.Prod
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.TableInputs.Scaled.Load

/-!
# `verifier::keccak::weights_of`: the buffer of zeros

`entry_step`, `pm_step`: the allocation. `z8_step`, `z1_step`: the zeros, eight scalars at a time and then one. `tl_step`: the last one, and the first word.
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Bus.X64.Sret
open ProverAsm.Bus.X64
open ProverX64V3Clmul.Verifier.KeccakWeightsOf (code)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (add64 sub64 mul64 esAt_snoc)
open ProverAsm.Bus.X64.LayoutTables (zero_test)
open ProverAsm.Bus.X64.TableInputs.Scaled (ww_edge)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 σ : RtState} {T : BitVec 64} {f : Label} {wins : Nat → List Window} {N : Nat} {words : List E} {len : Nat}
  {m0 d : MachineData} {g : Nat → BitVec 64} {st st' : MachineState} {A B : Cut2} {P P' : (Nat → BitVec 64) → DataMem → Prop} {Sy : SState} {σs : List (Nat × Sym)}
  {lim : List (Nat × Nat × Nat)}

theorem blk_edge {σs : List (Nat × Sym)} (h : sameLow σs) {env : Env} (hv : env.vars = g) : blk len (gOf σs env) = blk len g := by
  rw [blk, blk, gOf_low h (by decide), hv]

/-- **An edge between two cuts that hold the whole buffer.** -/
theorem edgeB (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (hb : Bases g) (hA : AtS k rt S fsz 24 σ0 m0 A (blk len) P g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σs A B 2 Sy lim = true) (hck : edgeCk fsz 24 A B lim = true) (hs : sameLow σs)
    (hT : ∀ g σ d, Bases g → g 17 = base fsz m0 → Held rt S 24 σ0 m0 (blk len g) σ d → P' g d.dmem → Tgt k S 24 σ0 m0 B g (blk len g) P' d)
    (hL : P' (gOf σs (A.envAt k g st.data)) st'.data.dmem) : AtS k rt S fsz 24 σ0 m0 B (blk len) P' (gOf σs (A.envAt k g st.data)) st' := by
  refine AtS.edge C hA hm hpc hok hck (blk_edge hs rfl) fun σ _ H' _ _ ↦ ?_
  have hbe : blk len (gOf σs (A.envAt k g st.data)) = blk len g := blk_edge hs rfl
  rw [← hbe] at H' ⊢
  exact hT _ σ _ (hb.edge hs rfl) ((gOf_low hs (by decide)).trans hA.base0) H' hL

/-- The low ghosts after a call. -/
theorem Bases.call (hb : Bases g) {res : List (Reg64 × Nat)} (h : sameLow σs) (hr : ∀ q ∈ res, 29 ≤ q.2) {env : Env} (hv : env.vars = g) {d2 : MachineData} :
    Bases (gC σs res [] env d2) := fun j hj ↦ by
  have : gC σs res [] env d2 (18 + j) = gOf σs env (18 + j) := by
    unfold gC
    rw [List.find?_eq_none.mpr fun q hq ↦ by have := hr q hq; simp; omega]
    rfl
  rw [this, gOf_low h (by omega), hv, hb j hj]

omit [Host] in
theorem mul3 [Kraken.Labels] {env : Env} {s : Sym} {n : Nat} (h : s.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .mul .W64 (.bin .add .W64 s (.bin .mul .W64 s (.lit 2))) (.lit 8)).eval env = BitVec.ofNat 64 (24 * n) := by
  simp only [Sym.eval, add64, mul64, h]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  ring

/-- **`malloc(24 len)`.** -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sc) (hSc : Sc + fsz ≤ S) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 entry (fun _ ↦ []) (fun _ _ ↦ True) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 pm (fun g ↦ mal (g 29) (24 * len)) PM g' st') st := by
  have hb := bases hA (rs := []) rfl rfl
  obtain ⟨h8, -, h16, hlt⟩ := I.length
  have g8 : g 8 = BitVec.ofNat 64 len := (hA.fixed.regs .r8).trans h8
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine AtS.malloc C hA hm hpc hmal (sz := 24 * len) (P' := PM) (bl' := fun g ↦ mal (g 29) (24 * len)) okEntry ckEntry hSc (fun _ ↦ ⟨?_, by omega⟩)
    fun σ σ2 d2 _ _ _ _ hal _ ↦ ⟨by rw [List.append_nil], ?_⟩
  · rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdiEntry]
    simp only [Sym.eval, add64, mul64]
    rw [show (entry.envAt k g st.data).vars 8 = BitVec.ofNat 64 len from g8, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega
  · exact tgt_of C (rs := []) (ro := []) (born := []) rfl rfl rfl rfl (hb.call (fun _ _ ↦ rfl) (by simp) rfl) hA.base0 I.aligned (fun _ h ↦ nomatch h) (fun _ _ h ↦ by simp at h)
      (fun _ h ↦ nomatch h) hal

omit [Host] in
theorem and7 (x : BitVec 64) : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (x.toNat % 8) := by
  have h := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 7).toNat % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem and_neg8 (x : BitVec 64) : BinOp.apply .and .W64 x (BitVec.ofNat 64 0xfffffffffffffff8) = BitVec.ofNat 64 (x.toNat / 8 * 8) := by
  have h : x &&& BitVec.ofNat 64 0xfffffffffffffff8 = x >>> 3 <<< 3 := by
    rw [show BitVec.ofNat 64 0xfffffffffffffff8 = BitVec.allOnes 64 <<< 3 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 3
    · simp [h]
    · simp [h, hi, show 3 + (i - 3) = i by omega, show i - 3 < 64 by omega]
  simp only [BinOp.apply, low_W64, ext_W64, h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]

omit [Host] in
/-- `n - 1`, as the code has it. -/
theorem pred_toNat {x : BitVec 64} (h : x.toNat = len) (h0 : 0 < len) : (x + 0xffffffffffffffff).toNat = len - 1 := by
  have e : (0xffffffffffffffff : BitVec 64) = -1 := by decide
  rw [e, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub, h, show (1 : BitVec 64).toNat = 1 from rfl]
  have := x.isLt
  omega

/-- The register's value, when the test of a null pointer fails. -/
theorem pm_regs {env : Env} (h : env.vars 8 = BitVec.ofNat 64 len) (h8 : len % 8 = 0) (h16 : 16 ≤ len) (hlt : len < 2 ^ 32) :
    (Sym.bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 8) (.lit 0xffffffffffffffff))) (.lit 7)).eval env = 7 ∧
      (Sym.bin .and .W64 (.bin .add .W64 (.var 8) (.lit 0xffffffffffffffff)) (.lit 0xfffffffffffffff8)).eval env = BitVec.ofNat 64 (len - 8) := by
  have e : (env.vars 8 + 0xffffffffffffffff).toNat = len - 1 := pred_toNat (by rw [h, BitVec.toNat_ofNat]; omega) (by omega)
  have hx : (Sym.bin .add .W64 (.var 8) (.lit 0xffffffffffffffff)).eval env = env.vars 8 + 0xffffffffffffffff := add64 _ _
  clear h
  revert e hx
  generalize (Sym.bin .add .W64 (.var 8) (.lit 0xffffffffffffffff)) = s
  generalize env.vars 8 + 0xffffffffffffffff = x
  intro e hx
  have h1 : (Sym.bin .and .W32 (.un .trunc .W32 s) (.lit 7)).eval env = BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (s.eval env)) (BitVec.ofNat 64 7) := rfl
  have h2 : (Sym.bin .and .W64 s (.lit 0xfffffffffffffff8)).eval env = BinOp.apply .and .W64 (s.eval env) (BitVec.ofNat 64 0xfffffffffffffff8) := rfl
  rw [h1, h2, hx]
  exact ⟨(and7 x).trans (by rw [e, show (len - 1) % 8 = 7 by omega]; rfl), (and_neg8 x).trans (by rw [e, show (len - 1) / 8 * 8 = len - 8 by omega])⟩

omit [Host] in
theorem arr_nil (h0 : g 29 ≠ 0) (h8 : (g 29).toNat % 8 = 0) (d : DataMem) : Arr (Array.replicate 0 0) g d :=
  ⟨h0, h8, by have := (g 29).isLt; unfold NoWrap; simp; omega, fun i hi ↦ by simp at hi⟩

/-- **The cut of eight zeros.** -/
theorem tgt8 (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (hb : Bases g) (h17 : g 17 = base fsz m0) (H : Held rt S 24 σ0 m0 (blk len g) σ d)
    {i : Nat} (h : PZ8 len i g d.dmem) (hP : P g d.dmem) : Tgt k S 24 σ0 m0 z8 g (blk len g) P d := by
  have hnw := blk_nw H
  have h41 := h.1.2
  have hi := h.2.2.1
  refine tgt_of C (rs := [(41, 192)]) (ro := []) (born := [13]) rfl rfl rfl rfl hb h17 I.aligned (by simp) (fun j q hq ↦ ?_) (fun _ h ↦ nomatch h) hP
  match j, hq with
  | 0, hq =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    simp only [h41]
    exact ⟨by decide, noWrap_sub hnw (by decide) (by omega), .inr ⟨by simp, fun t ht ↦ by rw [off, add_ofNat]; exact in_blk (by omega)⟩⟩

/-- **After `malloc`**: a failed allocation, or the zeros. -/
theorem pm_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 pm (fun g ↦ mal (g 29) (24 * len)) PM g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocStop st' ∨ ∃ g', AtS k rt S fsz 24 σ0 m0 z8 (blk len) (PZ8 len 0) g' st') st := by
  have hb := bases hA (rs := []) rfl rfl
  obtain ⟨σ, H, -, hal⟩ := id hA.p
  obtain ⟨h8, hm8, h16, hlt⟩ := I.length
  have g8 : g 8 = BitVec.ofNat 64 len := (hA.fixed.regs .r8).trans h8
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨.inr ⟨hpc.1, by
      rw [show reg st'.data .rdi = 8 from hm.regs .rdi _ rdiPm]
      decide⟩, hal.1 ((zero_test (.var 29) hc.1).mp rfl)⟩), fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h29 : g 29 ≠ 0 := fun h ↦ absurd ((zero_test (.var 29) hc.1).mpr h) (by decide)
  have hbl : mal (g 29) (24 * len) = blk len g := by rw [mal, ite_eq_right h29, blk]
  have hs : sameLow (σPm wPm.S1) := gPm.1
  have hr := pm_regs (env := pm.envAt k g st.data) g8 hm8 h16 hlt
  refine .done _ (.inr ⟨_, AtS.edge C hA hm hpc okPm (by decide +kernel) ?_ fun σ _ H' _ _ ↦ ?_⟩)
  · rw [hbl, blk, blk, gOf_low hs (by decide)]; rfl
  · rw [hbl] at H' ⊢
    have h29' : gOf (σPm wPm.S1) (pm.envAt k g st.data) 29 = g 29 := gOf_low hs (by decide)
    have hbe : blk len (gOf (σPm wPm.S1) (pm.envAt k g st.data)) = blk len g := by rw [blk, blk, h29']
    rw [← hbe] at H' ⊢
    have hL : PZ8 len 0 (gOf (σPm wPm.S1) (pm.envAt k g st.data)) st'.data.dmem := by
      refine ⟨⟨arr_nil (by rw [h29']; exact h29) (by rw [h29']; exact hal.2 h29) _, ?_⟩, rfl, by omega, ?_, ?_⟩
      · rw [h29']
        exact (BitVec.add_zero _).symm
      · show ((wPm.S1.reg .rcx).getD (.lit 0)).eval _ = _
        rw [rcxPm.1]
        exact hr.1
      · show ((wPm.S1.reg .rdx).getD (.lit 0)).eval _ = _
        rw [rcxPm.2]
        exact hr.2
    exact tgt8 C I (hb.edge hs rfl) ((gOf_low hs (by decide)).trans hA.base0) H' hL hL

/-- Zeros stored behind zeros. -/
theorem zeros_snoc {n i : Nat} {d d' : DataMem} {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) (h : Arr (Array.replicate i 0) g d) (hd : d' = m.dmem)
    (hr : env.regions[13]? = some (off (g 29) (24 * i), 24 * n)) (hs : storedW Sy 13 0 (List.replicate (3 * n) (.lit 0)) = true)
    (hk : ∀ t < 24 * i, d'.get? (g 29 + BitVec.ofNat 64 t) = d.get? (g 29 + BitVec.ofNat 64 t)) (hw : NoWrap (g 29) (24 * (i + n))) :
    Arr (Array.replicate (i + n) 0) g d' := by
  have h0 := h.congr (d' := d') fun t ht ↦ hk t (by simpa using ht)
  refine ⟨h.1, h.2.1, ?_⟩
  have key : ∀ j ≤ n, EsAt d' (g 29) (List.replicate (i + j) 0) := by
    intro j
    induction j with
    | zero => intro _; simpa using h0.2.2
    | succ j ih =>
      intro hj
      rw [show i + (j + 1) = i + j + 1 by omega, List.replicate_succ']
      have hnw : NoWrap (g 29) (24 * (i + j + 1)) := by unfold NoWrap at hw ⊢; omega
      refine esAt_snoc (ih (by omega)) ?_ (by simpa using hnw)
      rw [List.length_replicate]
      refine LayoutTables.esAt_of_limbs (noWrap_sub hw (by decide) (by omega)) fun l ↦ ?_
      have := word_leaf hm (j := 3 * j + l.val) (w := .lit 0) hr hs (by rw [List.getElem?_replicate]; rw [ite_eq_left (by omega)]) (by omega)
      rw [hd, add_ofNat]
      rw [off, add_ofNat, show 24 * i + (0 + 8 * (3 * j + l.val)) = 24 * (i + j) + 8 * l.val by omega] at this
      have e : ((0 : E).limb l).lane.toNat = 0 := by
        match l with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      rw [e]
      exact this
  rw [Array.toList_replicate]
  exact key n le_rfl

/-- The block's bytes before the region 13. -/
theorem kept_before (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) {A : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AtS k rt S fsz 24 σ0 m0 A (blk len) P g st)
    {lim : List (Nat × Nat × Nat)} (hl : limsOk fsz 24 A lim = true) {r n o : Nat} (hbo : A.born = [r]) (hr : (A.regions g)[r]? = some (off (g 29) o, n)) (hon : o + n ≤ 24 * len)
    {Sy : SState} {st' : MachineState} (hw : writesWithin Sy lim = true) (hm : Match (A.envAt k g st.data) Sy st'.data) {t : Nat} (ht : t < o ∨ o + n ≤ t) (ht' : t < 24 * len) :
    st'.data.dmem.get? (g 29 + BitVec.ofNat 64 t) = st.data.dmem.get? (g 29 + BitVec.ofNat 64 t) := by
  obtain ⟨σ, H, -⟩ := id hA.p
  have hnw := blk_nw H
  refine hA.kept_blk C hl hw hm H (in_blk ht') fun r' hr' b n' hb hin ↦ ?_
  rw [hbo, List.mem_singleton] at hr'
  subst hr'
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  by_cases hn : n = 0
  · subst hn
    exact absurd hin (by unfold InRange; omega)
  have hw' : NoWrap (off (g 29) o) n := by
    unfold NoWrap at hnw ⊢
    rw [off, toNat_add_ofNat _ _ (by omega)]
    omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hw', off, toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega), toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)] at hin
  omega

omit [Host] in
/-- A test of two words with `jne`. -/
theorem ne_test [Kraken.Labels] {env : Env} {a b : Sym} {c : Bool} (h : (SBool.not (.cmp .eq .W64 a b)).eval env = c) : c = false ↔ a.eval env = b.eval env := by
  rw [← h]
  show (!(CmpOp.apply .eq .W64 (a.eval env) (b.eval env))) = false ↔ _
  rw [LayoutTables.eq64]
  simp

omit [Host] in
/-- With `je`. -/
theorem eq_test [Kraken.Labels] {env : Env} {a b : Sym} {c : Bool} (h : (SBool.cmp .eq .W64 a b).eval env = c) : c = true ↔ a.eval env = b.eval env := by
  rw [← h]
  show CmpOp.apply .eq .W64 (a.eval env) (b.eval env) = true ↔ _
  rw [LayoutTables.eq64, beq_iff_eq]

omit [Host] in
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **The cut of one zero.** -/
theorem tgt1 (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (hb : Bases g) (h17 : g 17 = base fsz m0) (H : Held rt S 24 σ0 m0 (blk len g) σ d)
    {j : Nat} (h : PZ1 len j g d.dmem) (hP : P g d.dmem) : Tgt k S 24 σ0 m0 z1 g (blk len g) P d := by
  have hnw := blk_nw H
  have h41 := h.1.2
  have hj := h.2.1
  have h16 := I.length.2.2.1
  refine tgt_of C (rs := [(41, 24)]) (ro := []) (born := [13]) rfl rfl rfl rfl hb h17 I.aligned (by simp) (fun j q hq ↦ ?_) (fun q hq ↦ ?_) hP
  · match j, hq with
    | 0, hq =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      simp only [h41]
      exact ⟨by decide, noWrap_sub hnw (by decide) (by omega), .inr ⟨by simp, fun t ht ↦ by rw [off, add_ofNat]; exact in_blk (by omega)⟩⟩
  · rw [show z1.aliases = [(.bin .add .W64 (.var 33) (.var 31), 13, 0)] from rfl, List.mem_singleton] at hq
    subst hq
    have b13 : (z1.envAt k g d).base 13 = g 41 := Env.base_eq (n := 24) rfl
    show BinOp.apply .add .W64 (g 33) (g 31) = (z1.envAt k g d).base 13 + BitVec.ofInt 64 0
    rw [b13, add64, h.2.2.2.1, h.2.2.1, h41, off, add_ofNat, off, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    congr 2
    omega

/-- **The cut of the last zero.** -/
theorem tgtL (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (hb : Bases g) (h17 : g 17 = base fsz m0) (H : Held rt S 24 σ0 m0 (blk len g) σ d)
    (h : PZ (len - 1) g d.dmem) : Tgt k S 24 σ0 m0 tl g (blk len g) (PZ (len - 1)) d := by
  have hnw := blk_nw H
  have h41 := h.2
  have h16 := I.length.2.2.1
  refine tgt_of C (rs := [(41, 24)]) (ro := []) (born := [13]) rfl rfl rfl rfl hb h17 I.aligned (by simp) (fun j q hq ↦ ?_) (fun _ h ↦ nomatch h) h
  match j, hq with
  | 0, hq =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    simp only [h41]
    exact ⟨by decide, noWrap_sub hnw (by decide) (by omega), .inr ⟨by simp, fun t ht ↦ by rw [off, add_ofNat]; exact in_blk (by omega)⟩⟩

omit [Host] in
theorem ckZ : limsOk fsz 24 z8 [(13, 0, 192)] = true ∧ limsOk fsz 24 z8 [(13, 0, 192), (0, 0, 624)] = true ∧ limsOk fsz 24 z1 [(13, 0, 24)] = true ∧
    limsOk fsz 24 tl [(13, 0, 24), (0, 0, 624)] = true ∧ edgeCk fsz 24 z8 z8 [(13, 0, 192)] = true ∧ edgeCk fsz 24 z8 z1 [(13, 0, 192), (0, 0, 624)] = true ∧
    edgeCk fsz 24 z1 z1 [(13, 0, 24)] = true ∧ edgeCk fsz 24 z1 tl [(13, 0, 24)] = true ∧ edgeCk fsz 24 tl hd [(13, 0, 24), (0, 0, 624)] = true := by decide +kernel

/-- **Eight zeros.** -/
theorem z8_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) {i : Nat}
    (hA : AtS k rt S fsz 24 σ0 m0 z8 (blk len) (PZ8 len i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtS k rt S fsz 24 σ0 m0 z8 (blk len) (PZ8 len (i + 8)) g' st' ∧ i + 8 < len) ∨
      ∃ g', AtS k rt S fsz 24 σ0 m0 z1 (blk len) (PZ1 len 0) g' st') st := by
  have hb := bases hA (rs := [(41, 192)]) rfl rfl
  obtain ⟨σ, H, -, ⟨ha, h41⟩, hi8, hi, h31, h32⟩ := id hA.p
  obtain ⟨-, hm8, h16, hlt⟩ := I.length
  have hnw := blk_nw H
  have hr13 : (z8.envAt k g st.data).regions[13]? = some (off (g 29) (24 * i), 24 * 8) := by rw [← h41]; rfl
  have b13 : (z8.envAt k g st.data).base 13 = off (g 29) (24 * i) := Env.base_eq hr13
  have hsum : (Sym.bin .add .W64 (.lit 0xfffffffffffffff8) (.var 32)).eval (z8.envAt k g st.data) = BitVec.ofNat 64 (len - 8 - (i + 8)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 0xfffffffffffffff8) (g 32) = _
    rw [add64, h32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmem : ∀ {lim : List (Nat × Nat × Nat)} {Sy : SState} {st' : MachineState}, limsOk fsz 24 z8 lim = true → writesWithin Sy lim = true → storedW Sy 13 0 (List.replicate 24 (.lit 0)) = true →
      Match (z8.envAt k g st.data) Sy st'.data → Arr (Array.replicate (i + 8) 0) g st'.data.dmem := fun hl hw hs hm ↦
    zeros_snoc (n := 8) hm ha rfl hr13 hs (fun t ht ↦ kept_before C hA hl (r := 13) (n := 192) rfl hr13 (by omega) hw hm (.inl ht) (by omega))
      (by unfold NoWrap at hnw ⊢; omega)
  have hz : ∀ {c : Bool}, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 0xfffffffffffffff8) (.var 32)) (.lit 0))).eval (z8.envAt k g st.data) = c → (c = false ↔ i + 16 = len) := fun h ↦ by
    rw [ne_test h, hsum, show (Sym.lit 0).eval (z8.envAt k g st.data) = BitVec.ofNat 64 0 from rfl, ofNat_inj (by omega) (by omega)]
    omega
  have e41 : (Sym.ptr 13 192).eval (z8.envAt k g st.data) = off (g 29) (24 * (i + 8)) := by
    show (z8.envAt k g st.data).base 13 + BitVec.ofInt 64 192 = _
    rw [b13, off, show BitVec.ofInt 64 192 = BitVec.ofNat 64 192 from rfl, add_ofNat]
    congr 2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ8 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne : i + 16 ≠ len := fun h ↦ absurd ((hz hc.1).mpr h) (by decide)
    have hL : PZ8 len (i + 8) (gOf σZ8 (z8.envAt k g st.data)) st'.data.dmem :=
      ⟨⟨(hmem ckZ.1 (ww_edge okZ8) stZ.1 hm).ghost (gOf_low lowZ.1 (by decide)), e41.trans (by rw [show gOf σZ8 (z8.envAt k g st.data) 29 = g 29 from gOf_low lowZ.1 (by decide)])⟩,
        by omega, by omega, h31, hsum⟩
    refine .done _ (.inl ⟨_, edgeB C hb hA hm hpc okZ8 ckZ.2.2.2.2.1 lowZ.1 (fun _ _ _ b e H h ↦ tgt8 C I b e H h h) hL, by omega⟩)
  · refine absurd ((zero_test (.var 31) hc.1).mp rfl) ?_
    show g 31 ≠ 0
    rw [h31]
    decide
  · have he : i + 16 = len := (hz hc.2.1).mp rfl
    have hs := lowZ.2.1
    have h29 : gOf (σZ8' wZ8.S2) (z8.envAt k g st.data) 29 = g 29 := gOf_low hs (by decide)
    have hL : PZ1 len 0 (gOf (σZ8' wZ8.S2) (z8.envAt k g st.data)) st'.data.dmem := by
      refine ⟨⟨?_, ?_⟩, by decide, rfl, ?_, ?_⟩
      · rw [show len - 8 + 0 = i + 8 by omega]
        exact (hmem ckZ.2.1 (ww_edge okZ8') stZ.2.1 hm).ghost h29
      · rw [h29, show len - 8 + 0 = i + 8 by omega]; exact e41
      · rw [h29, show len - 8 = i + 8 by omega]; exact e41
      · show ((wZ8.S2.reg .rdx).getD (.lit 0)).eval _ = _
        rw [show (wZ8.S2.reg .rdx).getD (.lit 0) = .bin .add .W64 (.bin .shl .W32 (.var 31) (.lit 3)) (.bin .mul .W64 (.bin .shl .W32 (.var 31) (.lit 3)) (.lit 2)) from regZ.1]
        simp only [Sym.eval]
        rw [show (z8.envAt k g st.data).vars 31 = g 31 from rfl, h31]
        decide
    refine .done _ (.inr ⟨_, edgeB C hb hA hm hpc okZ8' ckZ.2.2.2.2.2.1 hs (fun _ _ _ b e H h ↦ tgt1 C I b e H h h) hL⟩)

/-- **One zero.** -/
theorem z1_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) {j : Nat}
    (hA : AtS k rt S fsz 24 σ0 m0 z1 (blk len) (PZ1 len j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtS k rt S fsz 24 σ0 m0 z1 (blk len) (PZ1 len (j + 1)) g' st') ∨
      ∃ g', AtS k rt S fsz 24 σ0 m0 tl (blk len) (PZ (len - 1)) g' st') st := by
  have hb := bases hA (rs := [(41, 24)]) rfl rfl
  obtain ⟨σ, H, -, ⟨ha, h41⟩, hj, h31, h33, h32⟩ := id hA.p
  obtain ⟨-, hm8, h16, hlt⟩ := I.length
  have hnw := blk_nw H
  have hr13 : (z1.envAt k g st.data).regions[13]? = some (off (g 29) (24 * (len - 8 + j)), 24 * 1) := by rw [← h41]; rfl
  have hsum : (Sym.bin .add .W64 (.lit 24) (.var 31)).eval (z1.envAt k g st.data) = BitVec.ofNat 64 (24 * (j + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 31) = _
    rw [add64, h31, ← BitVec.ofNat_add]
    congr 1
    omega
  have hmem : ∀ {Sy : SState} {st' : MachineState}, writesWithin Sy [(13, 0, 24)] = true → storedW Sy 13 0 (List.replicate 3 (.lit 0)) = true →
      Match (z1.envAt k g st.data) Sy st'.data → Arr (Array.replicate (len - 8 + j + 1) 0) g st'.data.dmem := fun hw hs hm ↦
    zeros_snoc (n := 1) hm ha rfl hr13 hs (fun t ht ↦ kept_before C hA ckZ.2.2.1 (r := 13) (n := 24) rfl hr13 (by omega) hw hm (.inl ht) (by omega))
      (by unfold NoWrap at hnw ⊢; omega)
  have hz : ∀ {c : Bool}, (SBool.not (.cmp .eq .W64 (.var 32) (.bin .add .W64 (.lit 24) (.var 31)))).eval (z1.envAt k g st.data) = c → (c = false ↔ j = 6) := fun h ↦ by
    rw [ne_test h, hsum, show (Sym.var 32).eval (z1.envAt k g st.data) = BitVec.ofNat 64 168 from h32, ofNat_inj (by omega) (by omega)]
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZ1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne : j ≠ 6 := fun h ↦ absurd ((hz hc.1).mpr h) (by decide)
    have hs := lowZ.2.2.1
    have h29 : gOf σZ1 (z1.envAt k g st.data) 29 = g 29 := gOf_low hs (by decide)
    have hL : PZ1 len (j + 1) (gOf σZ1 (z1.envAt k g st.data)) st'.data.dmem := by
      refine ⟨⟨(hmem (ww_edge okZ1) stZ.2.2.1 hm).ghost h29, ?_⟩, by omega, hsum, by rw [h29]; exact h33, h32⟩
      show BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 24) = _
      rw [add64, h41, h29, off, add_ofNat]
      congr 2
    refine .done _ (.inl ⟨_, edgeB C hb hA hm hpc okZ1 ckZ.2.2.2.2.2.2.1 hs (fun _ _ _ b e H h ↦ tgt1 C I b e H h h) hL⟩)
  · have he : j = 6 := (hz hc.1).mp rfl
    subst he
    have hs := lowZ.2.2.2.1
    have h29 : gOf (σZ1' wZ1.S1) (z1.envAt k g st.data) 29 = g 29 := gOf_low hs (by decide)
    have hL : PZ (len - 1) (gOf (σZ1' wZ1.S1) (z1.envAt k g st.data)) st'.data.dmem := by
      have := hmem (ww_edge okZ1') stZ.2.2.2.1 hm
      rw [show len - 8 + 6 + 1 = len - 1 by omega] at this
      refine ⟨this.ghost h29, ?_⟩
      show ((wZ1.S1.reg .rax).getD (.lit 0)).eval _ = _
      rw [show (wZ1.S1.reg .rax).getD (.lit 0) = .bin .add .W64 (.bin .add .W64 (.lit 24) (.var 31)) (.var 33) from regZ.2.1]
      show BinOp.apply .add .W64 ((Sym.bin .add .W64 (.lit 24) (.var 31)).eval (z1.envAt k g st.data)) (g 33) = _
      rw [hsum, add64, h33, h29, BitVec.add_comm, off, add_ofNat, off]
      congr 2
      omega
    refine .done _ (.inr ⟨_, edgeB C hb hA hm hpc okZ1' ckZ.2.2.2.2.2.2.2.1 hs (fun _ _ _ b e H h ↦ tgtL C I b e H h) hL⟩)

/-- **The cut of a word.** -/
theorem tgtH (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (hb : Bases g) (h17 : g 17 = base fsz m0)
    {w : Nat} (h : PO wins words len (reg m0 .rdx) w g d.dmem) : Tgt k S 24 σ0 m0 hd g (blk len g) (PO wins words len (reg m0 .rdx) w) d := by
  obtain ⟨⟨hw, -, h40, -⟩, -⟩ := id h
  refine tgt_of C (rs := [(40, 24)]) (ro := [13]) (born := []) rfl rfl rfl rfl hb h17 I.aligned (by simp) (fun j q hq ↦ ?_) (fun _ h ↦ nomatch h) h
  match j, hq with
  | 0, hq =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    simp only [h40]
    exact ⟨by decide, noWrap_sub (words_nw I.ptr) (by decide) (by omega), .inl ⟨by simp, by simp, fun t ht ↦ by rw [off, add_ofNat]; exact rd_word C (by omega)⟩⟩

/-- **The last zero**, and the first word. -/
theorem tl_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 tl (blk len) (PZ (len - 1)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 hd (blk len) (PO wins words len (reg m0 .rdx) 0) g' st') st := by
  have hb := bases hA (rs := [(41, 24)]) rfl rfl
  obtain ⟨σ, H, -, ha, h41⟩ := id hA.p
  obtain ⟨-, hm8, h16, hlt⟩ := I.length
  have hnw := blk_nw H
  have hr13 : (tl.envAt k g st.data).regions[13]? = some (off (g 29) (24 * (len - 1)), 24 * 1) := by rw [← h41]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wTl ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have hs := lowZ.2.2.2.2
  have hmem := zeros_snoc (n := 1) hm ha rfl hr13 stZ.2.2.2.2 (fun t ht ↦ kept_before C hA ckZ.2.2.2.1 (r := 13) (n := 24) rfl hr13 (by omega) (ww_edge okTl) hm (.inl ht) (by omega))
      (by unfold NoWrap at hnw ⊢; omega)
  rw [show len - 1 + 1 = len by omega] at hmem
  have g3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have g2 : g 2 = BitVec.ofNat 64 words.length := (hA.fixed.regs .rcx).trans I.count.1
  have hL : PO wins words len (reg m0 .rdx) 0 (gOf (σTl wTl.S0) (tl.envAt k g st.data)) st'.data.dmem := by
    refine ⟨⟨I.count.2.1, rfl, ?_, ?_⟩, hmem.ghost (gOf_low hs (by decide))⟩
    · show g 3 = _
      rw [g3]
      exact (BitVec.add_zero _).symm
    · show (frameW wTl.S0 128).eval _ = _
      rw [show frameW wTl.S0 128 = .bin .add .W64 (.var 3) (.bin .mul .W64 (.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 2) (.lit 2))) (.lit 8)) from regZ.2.2]
      show BinOp.apply .add .W64 (g 3) ((Sym.bin .mul .W64 (.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 2) (.lit 2))) (.lit 8)).eval (tl.envAt k g st.data)) = _
      rw [mul3 (env := tl.envAt k g st.data) (s := .var 2) (n := words.length) g2, add64, g3]
  refine .done _ ⟨_, edgeB C hb hA hm hpc okTl ckZ.2.2.2.2.2.2.2.2 hs (fun _ _ _ b e H h ↦ tgtH C I b e h) hL⟩

end

end ProverAsm.Verifier.X64.WeightsOf
