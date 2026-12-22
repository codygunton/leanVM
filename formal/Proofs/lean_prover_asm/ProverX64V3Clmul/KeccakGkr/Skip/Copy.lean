module

public import ProverX64V3Clmul.KeccakGkr.Skip.InitExec
public import ProverX64V3Clmul.KeccakGkr.Skip.Slot

/-!
# An empty slot's weight copies (x86-64)

`SkipBlock::new` copies word `c` of each of the weights' `1600` entries (`24` bytes each, from `src`,
the weights plus `8 c`) into a new vector of `1600` words at `dst`: `99` vector iterations of `16`
entries (`b13`, `b22`, `b31`), then `4` scalar ones of `4` (`b16`, `b25`, `b34`).

- `vec_iter`, `vec_loop`: one vector iteration, and the `99`.
- `sca_iter`, `sca_loop`: one scalar iteration, and the `4`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (exec_at_ro load_eq_wordOf pc_cond_false pc_cond_true)

@[expose] public section

/-- The value of a vector iteration's word `t`: the word at `24 t` of region 0. -/
theorem vv_eval [Kraken.Labels] (env : Env) {t : Nat} (ht : t < 16) :
    (vv t).eval env = env.load 0 (24 * t) 8 := by
  rcases vv_form t ht with h | h | h
  · rw [h]; rfl
  · rw [h, sp_eval]; rfl
  · rw [h, sp_eval, sp_eval]; rfl

end

section
variable [Host] {k : Nat}

omit [Host] in
theorem mapped_win {d : DataMem} {a : BitVec 64} {n o l : Nat} (h : Mapped d a n) (hl : o + l ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o) l := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (o + i) (by omega)

omit [Host] in
theorem noWrap_win {a : BitVec 64} {n o l : Nat} (h : NoWrap a n) (hl : o + l ≤ n) (hl0 : 0 < l) :
    NoWrap (a + BitVec.ofNat 64 o) l := by
  unfold NoWrap at h ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
theorem apart_win {a b : BitVec 64} {n m o l o' l' : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hl : o + l ≤ n) (hl' : o' + l' ≤ m) (h0 : 0 < l) (h0' : 0 < l') :
    Apart (a + BitVec.ofNat 64 o) l (b + BitVec.ofNat 64 o') l' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
/-- A byte of `[b, b + m)` is outside `[a + o, a + o + l)` when the two ranges are apart. -/
theorem not_inRange_win {a b : BitVec 64} {n m o l x : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hl : o + l ≤ n) (ho : o < n) (hx : x < m) :
    ¬ InRange (a + BitVec.ofNat 64 o) l (b + BitVec.ofNat 64 x) := by
  unfold Apart NoWrap at *
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **One vector iteration** (`b13`, `b22`, `b31`): from iteration `j < 99`, its source pointer
`ptr` at entry `16 j` of the entries at `src` and its index `idx` `12 + 16 j`, RAX the new vector
`dst`: words `16 j` to `16 j + 15` of the new vector are word `0` of the entries (each `24` bytes)
from `src + 384 j`; back to the block, or past it after the last; memory changed only in the
vector's `128` bytes. -/
theorem vec_iter {blk : List Directive} {kb : Nat} {ptr idx : Reg64} {S' : SState} {lbl : Label}
    (hk : blk.IsInfixAt Host.prog kb)
    (hx : exec blk (vecS ptr idx) = some (S', .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 16) (.reg idx)) (.lit 1596))) lbl))
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf kb)
    (hmem : S'.mem = v13.out.mem) (hrp : S'.reg ptr = some (.ptr 0 384))
    (hri : S'.reg idx = some (.bin .add .W64 (.lit 16) (.reg idx)))
    (hkeep : ∀ r ∈ allRegs, r ≠ ptr → r ≠ idx → S'.reg r = (vecS ptr idx).reg r)
    {src dst : BitVec 64} {j : Nat} (hj : j < 99) {st : MachineState}
    (hpc : st.pc = Host.addrOf kb) (hptr : reg st.data ptr = src + BitVec.ofNat 64 (384 * j))
    (hidx : reg st.data idx = BitVec.ofNat 64 (12 + 16 * j)) (hrax : reg st.data .rax = dst)
    (hsM : Mapped st.data.dmem (src + BitVec.ofNat 64 (384 * j)) 384)
    (hsN : NoWrap (src + BitVec.ofNat 64 (384 * j)) 384)
    (hdM : Mapped st.data.dmem (dst + BitVec.ofNat 64 (128 * j)) 128)
    (hdN : NoWrap (dst + BitVec.ofNat 64 (128 * j)) 128)
    (hap : Apart (src + BitVec.ofNat 64 (384 * j)) 384 (dst + BitVec.ofNat 64 (128 * j)) 128) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if j + 1 < 99 then Host.addrOf kb else Host.addrOf (kb + blk.length)) ∧
      reg st'.data ptr = src + BitVec.ofNat 64 (384 * (j + 1)) ∧
      reg st'.data idx = BitVec.ofNat 64 (12 + 16 * (j + 1)) ∧
      (∀ r, r ≠ ptr → r ≠ idx → reg st'.data r = reg st.data r) ∧
      (∀ t < 16, WordAt st'.data.dmem (dst + BitVec.ofNat 64 (128 * j + 8 * t)) 8
        (wordOf st.data.dmem (src + BitVec.ofNat 64 (384 * j + 24 * t)) 8)) ∧
      SameOutside st.data.dmem st'.data.dmem (InRange (dst + BitVec.ofNat 64 (128 * j)) 128) ∧
      Kept st.data.dmem st'.data.dmem ∧ st'.data.df = st.data.df) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  set s0 := src + BitVec.ofNat 64 (384 * j) with hs0
  set d0 := dst + BitVec.ofNat 64 (128 * j) with hd0
  let env : Env := { Env.ofMachine st.data [(s0, 384), (d0, 128)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hsM, hsN⟩, ⟨hdM, hdN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr1 : r = 1 := by simp only [env, List.mem_singleton] at hro; omega
    subst hr1
    have hr0 : r' = 0 := by omega
    subst hr0
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    unfold Apart at hap ⊢
    omega
  obtain ⟨hp0, hpo⟩ := vecS_reg ptr idx
  have hm0 : Match env (initRo [0] [384, 128] [(ptr, .ptr 0 0)] [] [] [(dstS idx, 1, 96)]) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data ptr = s0 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hptr]
    · show (dstS idx).eval env = d0 + BitVec.ofInt 64 96
      rw [dstS, eval_mkAdd64, eval_mkBin]
      show reg st.data .rax + BinOp.apply .mul .W64 (reg st.data idx) (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64, hrax, hidx, hd0]
      rw [show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from hz 96, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      congr 2
      ring
  have hm : Match env (vecS ptr idx) st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  refine exec_at_ro hk hx hwf (fun _ h ↦ by cases h) hpc hm fun st1 hm1 hpc1 ↦
    .done _ ⟨?_, ?_, ?_, fun r h1 h2 ↦ ?_, fun t ht ↦ ?_, fun a ha ↦ ?_, hm1.kept_ro hwf, hm1.df⟩
  · have hc : (BitVec.ofNat 64 16 + BitVec.ofNat 64 (12 + 16 * j) == BitVec.ofNat 64 1596) =
        decide (j = 98) := by
      rw [← BitVec.ofNat_add]
      by_cases h98 : j = 98
      · subst h98; decide
      · simp only [h98, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hpc1
    rw [show env.regs idx = BitVec.ofNat 64 (12 + 16 * j) from hidx, hc] at hpc1
    by_cases h98 : j = 98
    · simp only [h98, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
      exact hpc1
    · have hlt : j + 1 < 99 := by omega
      simp only [h98, decide_false, Bool.not_false, ↓reduceIte, hlt] at hpc1 ⊢
      exact hpc1.trans hlbl
  · rw [NativeRustcX64.reg, hm1.regs ptr _ hrp]
    show s0 + BitVec.ofInt 64 384 = _
    rw [show BitVec.ofInt 64 384 = BitVec.ofNat 64 384 from hz 384, hs0, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    congr 2
  · rw [NativeRustcX64.reg, hm1.regs idx _ hri]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data idx) = _
    simp only [BinOp.apply, low_W64, ext_W64, hidx]
    rw [← BitVec.ofNat_add]
    congr 1
    ring
  · rw [NativeRustcX64.reg, hm1.regs r _ ((hkeep r (mem_allRegs r) h1 h2).trans (hpo r h1))]
    rfl
  · have hb := hm1.bytesAt_write (r := 1) (o := 8 * t) (n := 8) rfl (by omega)
      (fun i hi ↦ by rw [hmem]; exact v13_find t ht i hi)
    have hw := ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt hb
    rw [vv_eval env ht, load_eq_wordOf] at hw
    have hbase : env.base 0 = s0 := rfl
    rw [hbase, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_lt_of_eq (ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8) (by norm_num))] at hw
    rw [hd0, hs0, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hw
    exact hw
  · refine hm1.get?_mem0_ro hwf fun hW ↦ ha ?_
    obtain ⟨w, hw, b, sz, hb, hin⟩ := written_in (fun w hw b sz hb ↦ by
      obtain ⟨hr, hle⟩ := v13_written w (hmem ▸ hw)
      rw [hr] at hb
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      omega) hW
    obtain ⟨hr, -⟩ := v13_written w (hmem ▸ hw)
    rw [hr] at hb
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hin


/-- **The vector iterations** (`b13`, `b22`, `b31`): from iteration `j`, the new vector's first
`16 j` words copied, to past the block with its first `1584` words word `0` of the first `1584`
entries from `src` in `d0`; memory `d0`'s but in the vector's `12672` bytes. -/
theorem vec_loop {blk : List Directive} {kb : Nat} {ptr idx : Reg64} {S' : SState} {lbl : Label}
    (hk : blk.IsInfixAt Host.prog kb)
    (hx : exec blk (vecS ptr idx) = some (S', .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 16) (.reg idx)) (.lit 1596))) lbl))
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf kb)
    (hmem : S'.mem = v13.out.mem) (hrp : S'.reg ptr = some (.ptr 0 384))
    (hri : S'.reg idx = some (.bin .add .W64 (.lit 16) (.reg idx)))
    (hkeep : ∀ r ∈ allRegs, r ≠ ptr → r ≠ idx → S'.reg r = (vecS ptr idx).reg r)
    (hia : idx ≠ .rax) (hpa : ptr ≠ .rax)
    {src dst : BitVec 64} {d0 : DataMem} (hsN : NoWrap src 38016) (hdN : NoWrap dst 12672)
    (hap : Apart src 38016 dst 12672) :
    ∀ n j, j + n + 1 = 99 → ∀ st : MachineState, st.pc = Host.addrOf kb →
      reg st.data ptr = src + BitVec.ofNat 64 (384 * j) →
      reg st.data idx = BitVec.ofNat 64 (12 + 16 * j) → reg st.data .rax = dst →
      Mapped st.data.dmem src 38016 → Mapped st.data.dmem dst 12672 →
      SameOutside d0 st.data.dmem (InRange dst (128 * j)) →
      (∀ e < 16 * j, WordAt st.data.dmem (dst + BitVec.ofNat 64 (8 * e)) 8
        (wordOf d0 (src + BitVec.ofNat 64 (24 * e)) 8)) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kb + blk.length) ∧
        reg st'.data ptr = src + BitVec.ofNat 64 38016 ∧ reg st'.data idx = BitVec.ofNat 64 1596 ∧
        (∀ r, r ≠ ptr → r ≠ idx → reg st'.data r = reg st.data r) ∧
        Kept st.data.dmem st'.data.dmem ∧ SameOutside d0 st'.data.dmem (InRange dst 12672) ∧
        (∀ e < 1584, WordAt st'.data.dmem (dst + BitVec.ofNat 64 (8 * e)) 8
          (wordOf d0 (src + BitVec.ofNat 64 (24 * e)) 8)) ∧ st'.data.df = st.data.df) st := by
  have hs := hsN
  have hd := hdN
  unfold NoWrap at hs hd
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro j hj st hpc hptr hidx hrax hsM hdM hso hw
    have hj99 : j < 99 := by omega
    refine (vec_iter hk hx hlbl hmem hrp hri hkeep hj99 hpc hptr hidx hrax
      (mapped_win hsM (by omega)) (noWrap_win hsN (by omega) (by omega))
      (mapped_win hdM (by omega)) (noWrap_win hdN (by omega) (by omega))
      (apart_win hap hsN hdN (by omega) (by omega) (by omega) (by omega))).bind
      fun st1 ⟨hpc1, hptr1, hidx1, hreg1, hw1, hso1, hk1, hdf1⟩ ↦ ?_
    -- The bytes outside the iteration's window kept, the source among them.
    have hso' : SameOutside d0 st1.data.dmem (InRange dst (128 * (j + 1))) := by
      intro a ha
      rw [hso1 a fun h ↦ ha ?_, hso a fun h ↦ ha ?_]
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h ⊢
        omega
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at h
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        omega
    have hsrc : ∀ x < 38016, st.data.dmem.get? (src + BitVec.ofNat 64 x) =
        d0.get? (src + BitVec.ofNat 64 x) := fun x hx ↦ hso _ fun h ↦ by
      have := not_inRange_win (o := 0) (l := 128 * j) (x := x) (Or.symm hap) hdN hsN (by omega)
        (by omega) hx
      rw [BitVec.add_zero] at this
      exact this h
    have hw' : ∀ e < 16 * (j + 1), WordAt st1.data.dmem (dst + BitVec.ofNat 64 (8 * e)) 8
        (wordOf d0 (src + BitVec.ofNat 64 (24 * e)) 8) := by
      intro e he
      by_cases hej : e < 16 * j
      · refine (hw e hej).of_agree fun i hi ↦ hso1 _ fun h ↦ ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ProverX64V3Clmul.Runtime.inRange_iff
          (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
      · have := hw1 (e - 16 * j) (by omega)
        rw [show 128 * j + 8 * (e - 16 * j) = 8 * e by omega,
          show 384 * j + 24 * (e - 16 * j) = 24 * e by omega] at this
        rwa [ProverAsm.Runtime.wordOf_congr (d' := d0) fun i hi ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsrc _ (by omega)] at this
    have hreg' : ∀ r, r ≠ ptr → r ≠ idx → reg st1.data r = reg st.data r := hreg1
  · -- The last iteration.
    have h98 : j = 98 := by omega
    subst h98
    simp only [show ¬ (98 + 1 < 99) by omega, ↓reduceIte] at hpc1
    exact Eventually.done _ ⟨hpc1, hptr1, hidx1, hreg', hk1, hso', fun e he ↦ hw' e (by omega), hdf1⟩
  · have hlt : j + 1 < 99 := by omega
    simp only [hlt, ↓reduceIte] at hpc1
    have hrax1 : reg st1.data .rax = dst := by rw [hreg1 .rax (Ne.symm hpa) (Ne.symm hia), hrax]
    refine Eventually.mono (ih (j + 1) (by omega) st1 hpc1 hptr1 hidx1 hrax1
      (fun x hx ↦ hk1 _ (hsM x hx)) (fun x hx ↦ hk1 _ (hdM x hx)) hso' hw') ?_
    rintro st2 ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, fun r ha hb ↦ (h4 r ha hb).trans (hreg1 r ha hb),
      fun a ha ↦ h5 a (hk1 a ha), h6, h7, h8.trans hdf1⟩

end

end ProverX64V3Clmul.KeccakGkr.Skip
