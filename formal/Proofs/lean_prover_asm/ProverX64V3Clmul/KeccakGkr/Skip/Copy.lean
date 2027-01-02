module

public import ProverX64V3Clmul.KeccakGkr.Skip.Conf
public import ProverX64V3Clmul.KeccakGkr.Skip.InitExec
public import ProverX64V3Clmul.KeccakGkr.Skip.Slot
public import ProverX64V3Clmul.KeccakGkr.Skip.Stop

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
theorem vv_eval [Host] (env : Env) {t : Nat} (ht : t < 16) :
    (vv t).eval env = env.load 0 (24 * t) 8 := by
  rcases vv_form t ht with h | h | h
  · rw [h]; rfl
  · rw [h, sp_eval]; rfl
  · rw [h, sp_eval, sp_eval]; rfl

end

public section
variable [Host] {Rd Wr : BitVec 64 → Prop} {k : Nat}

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

omit [Host] in
/-- The low byte of a `merge` of width `8`: the second operand's. -/
theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  simp only [BinOp.apply, low, BitVec.replaceLow, Width.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    show i < 64 by omega]
  rw [BitVec.append_eq, BitVec.getLsbD_append]
  simp [hi]

omit [Host] in
/-- Two `setb`s and'ed, tested against zero. -/
theorem setb_and (a b : BitVec 64) (p q : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 a (if p then 1#64 else 0#64))
      (BinOp.apply .merge .W8 b (if q then 1#64 else 0#64))) 0#64 = !(p && q) := by
  rw [show BinOp.apply .and .W8 (BinOp.apply .merge .W8 a (if p then 1#64 else 0#64))
      (BinOp.apply .merge .W8 b (if q then 1#64 else 0#64)) =
    ext .W8 (low .W8 (BinOp.apply .merge .W8 a (if p then 1#64 else 0#64)) &&&
      low .W8 (BinOp.apply .merge .W8 b (if q then 1#64 else 0#64))) from rfl, low8_merge, low8_merge]
  cases p <;> cases q <;> decide

omit [Host] in
/-- A block from `noS`: the registers it keeps. -/
theorem noS_reg [Host] {S' : SState} {m m' : MachineData} {rs : List Reg64}
    (hm : Match (Env.ofMachine m []) S' m') (hk : KeepsBut S' rs) {r : Reg64}
    (hr : rs.all (· != r) = true) : reg m' r = reg m r := by
  rw [NativeRustcX64.reg, hm.regs r _ (hk r (mem_allRegs r) hr)]
  rfl

omit [Host] in
theorem noS_wf [Kraken.Labels] (m : MachineData) : (Env.ofMachine m []).WF :=
  Env.wf_of trivial .nil

omit [Host] in
theorem noS_match [Kraken.Labels] (m : MachineData) : Match (Env.ofMachine m []) noS m :=
  match_ofMachine trivial trivial trivial trivial trivial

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
    (hap : Apart (src + BitVec.ofNat 64 (384 * j)) 384 (dst + BitVec.ofNat 64 (128 * j)) 128)
    (hsR : ∀ p, InRange src 38016 p → Rd p) (hdR : ∀ p, InRange dst 12672 p → Rd p ∧ Wr p) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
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
  refine exec_atA hk hx hwf (fun _ h ↦ by cases h) (envIn_regs ⟨⟨wr_sub hsR (by omega) (by decide), .inl (by simp [env])⟩,
    ⟨wr_sub (fun p h ↦ (hdR p h).1) (by omega) (by decide), .inr (wr_sub (fun p h ↦ (hdR p h).2) (by omega) (by decide))⟩, trivial⟩) hpc hm fun st1 hm1 hpc1 ↦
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
    (hap : Apart src 38016 dst 12672)
    (hsR : ∀ p, InRange src 38016 p → Rd p) (hdR : ∀ p, InRange dst 12672 p → Rd p ∧ Wr p) :
    ∀ n j, j + n + 1 = 99 → ∀ st : MachineState, st.pc = Host.addrOf kb →
      reg st.data ptr = src + BitVec.ofNat 64 (384 * j) →
      reg st.data idx = BitVec.ofNat 64 (12 + 16 * j) → reg st.data .rax = dst →
      Mapped st.data.dmem src 38016 → Mapped st.data.dmem dst 12672 →
      SameOutside d0 st.data.dmem (InRange dst (128 * j)) →
      (∀ e < 16 * j, WordAt st.data.dmem (dst + BitVec.ofNat 64 (8 * e)) 8
        (wordOf d0 (src + BitVec.ofNat 64 (24 * e)) 8)) →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kb + blk.length) ∧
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
      (apart_win hap hsN hdN (by omega) (by omega) (by omega) (by omega)) hsR hdR).bindR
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
    refine Eventually.monoR (ih (j + 1) (by omega) st1 hpc1 hptr1 hidx1 hrax1
      (fun x hx ↦ hk1 _ (hsM x hx)) (fun x hx ↦ hk1 _ (hdM x hx)) hso' hw') ?_
    rintro st2 ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, fun r ha hb ↦ (h4 r ha hb).trans (hreg1 r ha hb),
      fun a ha ↦ h5 a (hk1 a ha), h6, h7, h8.trans hdf1⟩


/-- **One scalar iteration** (`b16`, `b25`, `b34`): from iteration `j < 4`, RDX `o` past entry
`1584 + 4 j` of the entries at `src`, RCX `1587 + 4 j`, RAX the new vector `dst`: words
`1584 + 4 j` to `1587 + 4 j` of the new vector are word `0` of the entries from there; back to the
block, or past it after the last; memory changed only in the vector's `32` bytes. -/
theorem sca_iter {blk : List Directive} {kb : Nat} {o : Nat} {S' : SState} {lbl : Label}
    (hk : blk.IsInfixAt Host.prog kb)
    (hx : exec blk (scaS o) = some (S', .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 4) (.reg .rcx)) (.lit 1603))) lbl))
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf kb)
    (hmem : S'.mem = s16.out.mem) (hout : ScaOut o S')
    {src dst : BitVec 64} {j : Nat} (hj : j < 4) {st : MachineState}
    (hpc : st.pc = Host.addrOf kb)
    (hrdx : reg st.data .rdx = src + BitVec.ofNat 64 (24 * (1584 + 4 * j) + o))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (1587 + 4 * j)) (hrax : reg st.data .rax = dst)
    (hsM : Mapped st.data.dmem (src + BitVec.ofNat 64 (24 * (1584 + 4 * j))) 80)
    (hsN : NoWrap (src + BitVec.ofNat 64 (24 * (1584 + 4 * j))) 80)
    (hdM : Mapped st.data.dmem (dst + BitVec.ofNat 64 (8 * (1584 + 4 * j))) 32)
    (hdN : NoWrap (dst + BitVec.ofNat 64 (8 * (1584 + 4 * j))) 32)
    (hap : Apart (src + BitVec.ofNat 64 (24 * (1584 + 4 * j))) 80
      (dst + BitVec.ofNat 64 (8 * (1584 + 4 * j))) 32)
    (hsR : ∀ p, InRange src 38384 p → Rd p) (hdR : ∀ p, InRange dst 12800 p → Rd p ∧ Wr p) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦
      st'.pc = (if j + 1 < 4 then Host.addrOf kb else Host.addrOf (kb + blk.length)) ∧
      reg st'.data .rdx = src + BitVec.ofNat 64 (24 * (1584 + 4 * (j + 1)) + o) ∧
      reg st'.data .rcx = BitVec.ofNat 64 (1587 + 4 * (j + 1)) ∧
      (∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → reg st'.data r = reg st.data r) ∧
      (∀ t < 4, WordAt st'.data.dmem (dst + BitVec.ofNat 64 (8 * (1584 + 4 * j) + 8 * t)) 8
        (wordOf st.data.dmem (src + BitVec.ofNat 64 (24 * (1584 + 4 * j) + 24 * t)) 8)) ∧
      SameOutside st.data.dmem st'.data.dmem
        (InRange (dst + BitVec.ofNat 64 (8 * (1584 + 4 * j))) 32) ∧
      Kept st.data.dmem st'.data.dmem ∧ st'.data.df = st.data.df) st := by
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  set s0 := src + BitVec.ofNat 64 (24 * (1584 + 4 * j)) with hs0
  set d0 := dst + BitVec.ofNat 64 (8 * (1584 + 4 * j)) with hd0
  let env : Env := { Env.ofMachine st.data [(s0, 80), (d0, 32)] with roRegions := [0] }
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
  obtain ⟨hrcx', hrdx', hkeep⟩ := hout
  obtain ⟨hd0', hdo⟩ := scaS_reg (o : Int)
  have hm : Match env (scaS o) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rdx = s0 + BitVec.ofInt 64 (o : Int)
      rw [hz o, hrdx, hs0, BitVec.add_assoc, ← BitVec.ofNat_add]
    · show (dstS .rcx).eval env = d0 + BitVec.ofInt 64 24
      rw [dstS, eval_mkAdd64, eval_mkBin]
      show reg st.data .rax + BinOp.apply .mul .W64 (reg st.data .rcx) (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64, hrax, hrcx, hd0]
      rw [show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from hz 24, BitVec.add_assoc,
        ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      congr 2
      ring
  refine exec_atA hk hx hwf (fun _ h ↦ by cases h) (envIn_regs ⟨⟨wr_sub hsR (by omega) (by decide), .inl (by simp [env])⟩,
    ⟨wr_sub (fun p h ↦ (hdR p h).1) (by omega) (by decide), .inr (wr_sub (fun p h ↦ (hdR p h).2) (by omega) (by decide))⟩, trivial⟩) hpc hm fun st1 hm1 hpc1 ↦
    .done _ ⟨?_, ?_, ?_, fun r h1 h2 h3 ↦ ?_, fun t ht ↦ ?_, fun a ha ↦ ?_, hm1.kept_ro hwf, hm1.df⟩
  · have hc : (BitVec.ofNat 64 4 + BitVec.ofNat 64 (1587 + 4 * j) == BitVec.ofNat 64 1603) =
        decide (j = 3) := by
      rw [← BitVec.ofNat_add]
      by_cases h3 : j = 3
      · subst h3; decide
      · simp only [h3, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
    simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hpc1
    rw [show env.regs .rcx = BitVec.ofNat 64 (1587 + 4 * j) from hrcx, hc] at hpc1
    by_cases h3 : j = 3
    · simp only [h3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1 ⊢
      exact hpc1
    · have hlt : j + 1 < 4 := by omega
      simp only [h3, decide_false, Bool.not_false, ↓reduceIte, hlt] at hpc1 ⊢
      exact hpc1.trans hlbl
  · rw [NativeRustcX64.reg, hm1.regs .rdx _ hrdx']
    show s0 + BitVec.ofInt 64 ((o : Int) + 96) = _
    rw [show ((o : Int) + 96) = ((o + 96 : Nat) : Int) by omega, hz, hs0, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    congr 2
    ring
  · rw [NativeRustcX64.reg, hm1.regs .rcx _ hrcx']
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rcx) = _
    simp only [BinOp.apply, low_W64, ext_W64, hrcx]
    rw [← BitVec.ofNat_add]
    congr 1
    ring
  · rw [NativeRustcX64.reg, hm1.regs r _ ((hkeep r (mem_allRegs r) h1 h2 h3).trans (hdo r h2))]
    rfl
  · have hb := hm1.bytesAt_write (r := 1) (o := 8 * t) (n := 8) rfl (by omega)
      (fun i hi ↦ by rw [hmem]; exact s16_find t ht i hi)
    have hw := ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt hb
    simp only [Sym.eval] at hw
    rw [load_eq_wordOf] at hw
    have hbase : env.base 0 = s0 := rfl
    rw [hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_eq
      (ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8) (by norm_num))] at hw
    rw [hd0, hs0, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hw
    exact hw
  · refine hm1.get?_mem0_ro hwf fun hW ↦ ha ?_
    obtain ⟨w, hw, b, sz, hb, hin⟩ := written_in (fun w hw b sz hb ↦ by
      obtain ⟨hr, hle⟩ := s16_written w (hmem ▸ hw)
      rw [hr] at hb
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      omega) hW
    obtain ⟨hr, -⟩ := s16_written w (hmem ▸ hw)
    rw [hr] at hb
    simp only [env, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hin

/-- **The scalar iterations** (`b16`, `b25`, `b34`): from iteration `j`, the new vector's first
`1584 + 4 j` words copied, to past the block with all `1600` copied from `src` in `d0`; memory
`d0`'s but in the vector's `12800` bytes. -/
theorem sca_loop {blk : List Directive} {kb : Nat} {o : Nat} {S' : SState} {lbl : Label}
    (hk : blk.IsInfixAt Host.prog kb)
    (hx : exec blk (scaS o) = some (S', .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 4) (.reg .rcx)) (.lit 1603))) lbl))
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf kb)
    (hmem : S'.mem = s16.out.mem) (hout : ScaOut o S')
    {src dst : BitVec 64} {d0 : DataMem} (hsN : NoWrap src 38384) (hdN : NoWrap dst 12800)
    (hap : Apart src 38384 dst 12800)
    (hsR : ∀ p, InRange src 38384 p → Rd p) (hdR : ∀ p, InRange dst 12800 p → Rd p ∧ Wr p) :
    ∀ n j, j + n + 1 = 4 → ∀ st : MachineState, st.pc = Host.addrOf kb →
      reg st.data .rdx = src + BitVec.ofNat 64 (24 * (1584 + 4 * j) + o) →
      reg st.data .rcx = BitVec.ofNat 64 (1587 + 4 * j) → reg st.data .rax = dst →
      Mapped st.data.dmem src 38384 → Mapped st.data.dmem dst 12800 →
      SameOutside d0 st.data.dmem (InRange dst (8 * (1584 + 4 * j))) →
      (∀ e < 1584 + 4 * j, WordAt st.data.dmem (dst + BitVec.ofNat 64 (8 * e)) 8
        (wordOf d0 (src + BitVec.ofNat 64 (24 * e)) 8)) →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kb + blk.length) ∧
        (∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → reg st'.data r = reg st.data r) ∧
        Kept st.data.dmem st'.data.dmem ∧ SameOutside d0 st'.data.dmem (InRange dst 12800) ∧
        (∀ e < 1600, WordAt st'.data.dmem (dst + BitVec.ofNat 64 (8 * e)) 8
          (wordOf d0 (src + BitVec.ofNat 64 (24 * e)) 8)) ∧ st'.data.df = st.data.df) st := by
  have hs := hsN
  have hd := hdN
  unfold NoWrap at hs hd
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro j hj st hpc hrdx hrcx hrax hsM hdM hso hw
    have hj4 : j < 4 := by omega
    refine (sca_iter hk hx hlbl hmem hout hj4 hpc hrdx hrcx hrax
      (mapped_win hsM (by omega)) (noWrap_win hsN (by omega) (by omega))
      (mapped_win hdM (by omega)) (noWrap_win hdN (by omega) (by omega))
      (apart_win hap hsN hdN (by omega) (by omega) (by omega) (by omega)) hsR hdR).bindR
      fun st1 ⟨hpc1, hrdx1, hrcx1, hreg1, hw1, hso1, hk1, hdf1⟩ ↦ ?_
    have hso' : SameOutside d0 st1.data.dmem (InRange dst (8 * (1584 + 4 * (j + 1)))) := by
      intro a ha
      rw [hso1 a fun h ↦ ha ?_, hso a fun h ↦ ha ?_]
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h ⊢
        omega
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega)] at h
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
        omega
    have hsrc : ∀ x < 38384, st.data.dmem.get? (src + BitVec.ofNat 64 x) =
        d0.get? (src + BitVec.ofNat 64 x) := fun x hx ↦ hso _ fun h ↦ by
      have := not_inRange_win (o := 0) (l := 8 * (1584 + 4 * j)) (x := x) (Or.symm hap) hdN hsN
        (by omega) (by omega) hx
      rw [BitVec.add_zero] at this
      exact this h
    have hw' : ∀ e < 1584 + 4 * (j + 1), WordAt st1.data.dmem (dst + BitVec.ofNat 64 (8 * e)) 8
        (wordOf d0 (src + BitVec.ofNat 64 (24 * e)) 8) := by
      intro e he
      by_cases hej : e < 1584 + 4 * j
      · refine (hw e hej).of_agree fun i hi ↦ hso1 _ fun h ↦ ?_
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ProverX64V3Clmul.Runtime.inRange_iff
          (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
      · have := hw1 (e - (1584 + 4 * j)) (by omega)
        rw [show 8 * (1584 + 4 * j) + 8 * (e - (1584 + 4 * j)) = 8 * e by omega,
          show 24 * (1584 + 4 * j) + 24 * (e - (1584 + 4 * j)) = 24 * e by omega] at this
        rwa [ProverAsm.Runtime.wordOf_congr (d' := d0) fun i hi ↦ by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsrc _ (by omega)] at this
  · have h3 : j = 3 := by omega
    subst h3
    simp only [show ¬ (3 + 1 < 4) by omega, ↓reduceIte] at hpc1
    exact Eventually.done _ ⟨hpc1, hreg1, hk1, by simpa using hso', fun e he ↦ hw' e (by omega), hdf1⟩
  · have hlt : j + 1 < 4 := by omega
    simp only [hlt, ↓reduceIte] at hpc1
    have hrax1 : reg st1.data .rax = dst := by
      rw [hreg1 .rax (by decide) (by decide) (by decide), hrax]
    refine Eventually.monoR (ih (j + 1) (by omega) st1 hpc1 hrdx1 hrcx1 hrax1
      (fun x hx ↦ hk1 _ (hsM x hx)) (fun x hx ↦ hk1 _ (hdM x hx)) hso' hw') ?_
    rintro st2 ⟨h1, h4, h5, h6, h7, h8⟩
    exact ⟨h1, fun r ha hb hc ↦ (h4 r ha hb hc).trans (hreg1 r ha hb hc),
      fun a ha ↦ h5 a (hk1 a ha), h6, h7, h8.trans hdf1⟩


theorem label_8_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_8" = Host.addrOf (k + b165Offset) :=
  hp.label (j := b165Offset) (by decide +kernel)
theorem label_9_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_9" = Host.addrOf (k + b168Offset) :=
  hp.label (j := b168Offset) (by decide +kernel)
theorem label_12_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_12" = Host.addrOf (k + b12Offset) :=
  hp.label (j := b12Offset) (by decide +kernel)
theorem label_13_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_13" = Host.addrOf (k + b13Offset) :=
  hp.label (j := b13Offset) (by decide +kernel)
theorem label_16_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_16" = Host.addrOf (k + b16Offset) :=
  hp.label (j := b16Offset) (by decide +kernel)

omit [Host] in
theorem bne_of_ne {a r : Reg64} (h : r ≠ a) : (a != r) = true := by
  cases a <;> cases r <;> first | rfl | exact absurd rfl h

omit [Host] in
/-- `KeepsBut` for two registers. -/
theorem all_ne2 {a b r : Reg64} (h1 : r ≠ a) (h2 : r ≠ b) : [a, b].all (· != r) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨bne_of_ne h1, bne_of_ne h2⟩

/-- **`handle_error`** (`b168`): from `b168`, the frame at RSP, the exit of a failed `Vec` allocation. -/
theorem handle_error_call (hp : Placed code k) {F : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b168Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) (href : Host.refuses) :
    Eventually (step1Acc Rd Wr Host.exe) VecExit st := by
  let env : Env := Env.ofMachine st.data [(F - 8#64, 33896)] (fun _ ↦ 0)
    (Host.addrOf (k + b168Offset + b168.length)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hfrM, show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩,
    trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm : Match env fS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from BitVec.ofInt_natCast 64 8, BitVec.sub_add_cancel]
    exact hrsp
  obtain ⟨hx, -⟩ := p168_out
  refine exec_atAF (b168_in_code.trans hp.1 (by decide)) p168.run hwf (fun _ _ ↦ rfl)
    (envIn_regs ⟨⟨wr_all (fun p h ↦ (hFr p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hFr p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) hpc hm
    fun st2 hm2 hpc2 ↦ .done _ ⟨?_, ?_, href⟩
  · rw [hx] at hpc2
    exact hpc2.1
  · rw [NativeRustcX64.reg, hm2.regs .rdi _ p168_rdi]
    exact (by decide : (8#64 : BitVec 64) ≠ 0)

/-- **A failed allocation of a weight vector** (`b165`, `b166`, `b167`, to `b168`): the frame at
RSP, `handle_error`. -/
theorem alloc_fail (hp : Placed code k) {F : BitVec 64} {st : MachineState} {c : Nat} (hc : c < 3)
    (hpc : st.pc = Host.addrOf (k + [b165Offset, b166Offset, b167Offset].getD c 0))
    (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) (href : Host.refuses) :
    Eventually (step1Acc Rd Wr Host.exe) VecExit st := by
  have hgo : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + b168Offset) →
      st1.data.dmem = st.data.dmem → reg st1.data .rsp = reg st.data .rsp →
      Eventually (step1Acc Rd Wr Host.exe) VecExit st1 := fun st1 hpc1 hd1 hr1 ↦
    handle_error_call hp hpc1 (hr1.trans hrsp) (by rw [hd1]; exact hfrM) hfrN hFr href
  match c, hc with
  | 0, _ =>
    obtain ⟨hx0, hmem0, hk0⟩ := p165_out
    exact exec_atAF (b165_in_code.trans hp.1 (by decide)) p165.run (noS_wf st.data)
      (fun _ h ↦ by rw [hx0] at h; cases h) (envIn_regs trivial) hpc (noS_match st.data) fun st1 hm1 hpc1 ↦ by
        rw [hx0] at hpc1
        exact hgo st1 (hpc1.trans (label_9_eq hp)) (hm1.dmem_eq (noS_wf _) hmem0)
          (noS_reg hm1 hk0 (r := .rsp) (by decide))
  | 1, _ =>
    obtain ⟨hx0, hmem0, hk0⟩ := p166_out
    exact exec_atAF (b166_in_code.trans hp.1 (by decide)) p166.run (noS_wf st.data)
      (fun _ h ↦ by rw [hx0] at h; cases h) (envIn_regs trivial) hpc (noS_match st.data) fun st1 hm1 hpc1 ↦ by
        rw [hx0] at hpc1
        exact hgo st1 (hpc1.trans (label_9_eq hp)) (hm1.dmem_eq (noS_wf _) hmem0)
          (noS_reg hm1 hk0 (r := .rsp) (by decide))
  | 2, _ =>
    obtain ⟨hx0, hmem0, hk0⟩ := p167_out
    exact exec_atAF (b167_in_code.trans hp.1 (by decide)) p167.run (noS_wf st.data)
      (fun _ h ↦ by rw [hx0] at h; cases h) (envIn_regs trivial) hpc (noS_match st.data) fun st1 hm1 hpc1 ↦ by
        rw [hx0] at hpc1
        exact hgo st1 (hpc1.trans (by rw [Nat.add_assoc, b167_next]))
          (hm1.dmem_eq (noS_wf _) hmem0) (noS_reg hm1 hk0 (r := .rsp) (by decide))


/-- **Copy `0`** (`b9` to `b16`): from `b9` after `malloc(12800)`, RAX the block `buf` and RBX the
weights `W` (`1600` entries of `24` bytes): a null block to `handle_error`; else the block is apart
from the weights (`b10`) and its `1600` words become word `0` of the entries (`b12` to `b16`), to
`b17`; memory changed only in the block, RCX, RDX and RSI clobbered. -/
theorem copy0_run (hp : Placed code k) {F W buf : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hrax : reg st.data .rax = buf) (hrbx : reg st.data .rbx = W)
    (hWM : Mapped st.data.dmem W 38400) (hWN : NoWrap W 38400)
    (hnull : buf = 0 → Host.refuses)
    (hbuf : buf ≠ 0 → Mapped st.data.dmem buf 12800 ∧ NoWrap buf 12800 ∧ Apart W 38400 buf 12800)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p)
    (hWR : ∀ p, InRange W 38400 p → Rd p) (hBR : buf ≠ 0 → ∀ p, InRange buf 12800 p → Rd p ∧ Wr p) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ (buf = 0 ∧ VecExit st') ∨ (buf ≠ 0 ∧
      st'.pc = Host.addrOf (k + b17Offset) ∧
      (∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → reg st'.data r = reg st.data r) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange buf 12800) ∧
      (∀ e < 1600, WordAt st'.data.dmem (buf + BitVec.ofNat 64 (8 * e)) 8
        (wordOf st.data.dmem (W + BitVec.ofNat 64 (24 * e)) 8)) ∧ st'.data.df = st.data.df)) st := by
  -- `b9`: a null block.
  obtain ⟨hx1, hmem1, hk1⟩ := i9_out
  refine exec_atAF (b9_in_code.trans hp.1 (by decide)) i9.run (noS_wf st.data)
    (fun _ h ↦ by rw [hx1] at h; cases h) (envIn_regs trivial) hpc (noS_match st.data) fun st1 hm1 hpc1 ↦ ?_
  rw [hx1] at hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (noS_wf _) hmem1
  have hreg1 : ∀ r, reg st1.data r = reg st.data r := fun r ↦ noS_reg hm1 hk1 rfl
  have hc1 : (BinOp.apply .and .W64 buf buf == 0#64) = decide (buf = 0) := by
    by_cases h : buf = 0
    · simp [BinOp.apply, h]
    · simp [BinOp.apply]
      rfl
  by_cases hb0 : buf = 0
  · have hpc1 : st1.pc = Host.addrOf (k + b165Offset) := by
      rw [← label_8_eq hp]
      refine pc_cond_true hpc1 ?_
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
      rw [show (Env.ofMachine st.data []).regs .rax = buf from hrax, hc1]
      simp [hb0]
    exact (alloc_fail hp (c := 0) (by decide) hpc1 ((hreg1 .rsp).trans hrsp) (by rw [hd1]; exact hfrM)
      hfrN hFr (hnull hb0)).monoR
      fun _ h ↦ .inl ⟨hb0, h⟩
  obtain ⟨hbM, hbN, hap⟩ := hbuf hb0
  have hBR := hBR hb0
  have hpc1 : st1.pc = Host.addrOf (k + b10Offset) := by
    refine (pc_cond_false hpc1 ?_).trans (by rw [Nat.add_assoc, b9_next])
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
    rw [show (Env.ofMachine st.data []).regs .rax = buf from hrax, hc1]
    simpa using hb0
  -- `b10`: the block apart from the weights.
  obtain ⟨hx2, hmem2, hk2⟩ := i10_out
  refine exec_atAF (b10_in_code.trans hp.1 (by decide)) i10.run (noS_wf st1.data)
    (fun _ h ↦ by rw [hx2] at h; cases h) (envIn_regs trivial) hpc1 (noS_match st1.data) fun st2 hm2 hpc2 ↦ ?_
  rw [hx2] at hpc2
  have hpc2 : st2.pc = Host.addrOf (k + b12Offset) := by
    rw [← label_12_eq hp]
    refine pc_cond_true hpc2 ?_
    have hra : (Env.ofMachine st1.data []).regs .rax = buf := (hreg1 .rax).trans hrax
    have hrb : (Env.ofMachine st1.data []).regs .rbx = W := (hreg1 .rbx).trans hrbx
    simp only [overlapC, SBool.eval, Sym.eval, ↓reduceIte, hra, hrb]
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, setb_and]
    have hWn := hWN
    have hbn := hbN
    unfold NoWrap at hWn hbn
    unfold Apart at hap
    have hp1 : CmpOp.apply .ult .W64 buf (BinOp.apply .add .W64 W (BitVec.ofNat 64 (38384 + 0))) =
        decide (buf.toNat < W.toNat + 38384) := by
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult]
      rw [toNat_add_ofNat W (38384 + 0) (by omega)]
    have hq1 : CmpOp.apply .ult .W64 W (BinOp.apply .add .W64 buf 12800#64) =
        decide (W.toNat < (buf.toNat + 12800) % 2 ^ 64) := by
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult, BitVec.toNat_add]
      rfl
    rw [hp1, hq1]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
    omega
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq (noS_wf _) hmem2).trans hd1
  have hreg2 : ∀ r, r ≠ .rcx → r ≠ .rdx → reg st2.data r = reg st.data r := fun r h1 h2 ↦
    (noS_reg hm2 hk2 (all_ne2 h1 h2)).trans (hreg1 r)
  -- `b12`: the vector iterations' registers.
  obtain ⟨hx3, hmem3, hrcx3, hrdx3, hk3⟩ := i12_out
  refine exec_atAF (b12_in_code.trans hp.1 (by decide)) i12.run (noS_wf st2.data)
    (fun _ h ↦ by rw [hx3] at h; cases h) (envIn_regs trivial) hpc2 (noS_match st2.data) fun st3 hm3 hpc3 ↦ ?_
  rw [hx3] at hpc3
  have hd3 : st3.data.dmem = st.data.dmem := (hm3.dmem_eq (noS_wf _) hmem3).trans hd2
  have hreg3 : ∀ r, r ≠ .rcx → r ≠ .rdx → reg st3.data r = reg st.data r := fun r h1 h2 ↦
    (noS_reg hm3 hk3 (all_ne2 h1 h2)).trans (hreg2 r h1 h2)
  have hrcx3' : reg st3.data .rcx = BitVec.ofNat 64 (12 + 16 * 0) := by
    rw [NativeRustcX64.reg, hm3.regs .rcx _ hrcx3]; rfl
  have hrdx3' : reg st3.data .rdx = W + BitVec.ofNat 64 (384 * 0) := by
    rw [NativeRustcX64.reg, hm3.regs .rdx _ hrdx3, BitVec.add_zero]
    exact (hreg2 .rbx (by decide) (by decide)).trans hrbx
  obtain ⟨hx13, hp13, hi13, hk13⟩ := v13_out
  have hb13 : b13.IsInfixAt Host.prog (k + b13Offset) := b13_in_code.trans hp.1 (by decide)
  refine (vec_loop (d0 := st.data.dmem) hb13 (hx13 ▸ v13.run) (label_13_eq hp) rfl hp13 hi13 hk13
    (by decide) (by decide) (by unfold NoWrap at hWN ⊢; omega) (by unfold NoWrap at hbN ⊢; omega)
    (by unfold Apart at hap ⊢; omega)
    (fun p h ↦ hWR p (by unfold InRange at h ⊢; omega)) (fun p h ↦ hBR p (by unfold InRange at h ⊢; omega)) 98 0 rfl st3
    (hpc3.trans (by rw [Nat.add_assoc, b12_next])) hrdx3' hrcx3'
    ((hreg3 .rax (by decide) (by decide)).trans hrax) (by rw [hd3]; exact fun x hx ↦ hWM x (by omega))
    (by rw [hd3]; exact fun x hx ↦ hbM x (by omega))
    (fun a ha ↦ by rw [hd3]) (fun e he ↦ absurd he (by omega))).bindR
    fun st4 ⟨hpc4, hrdx4, hrcx4, hreg4, hk4, hso4, hw4, hdf4⟩ ↦ ?_
  -- `b14`, `b15`: the scalar iterations' registers.
  obtain ⟨hx5, hmem5, hrcx5, hk5⟩ := i14_out
  refine exec_atAF (b14_in_code.trans hp.1 (by decide)) i14.run (noS_wf st4.data)
    (fun _ h ↦ by rw [hx5] at h; cases h) (envIn_regs trivial) (hpc4.trans (by rw [Nat.add_assoc, b13_next]))
    (noS_match st4.data) fun st5 hm5 hpc5 ↦ ?_
  rw [hx5] at hpc5
  obtain ⟨hx6, hmem6, hrcx6, hrdx6, hk6⟩ := i15_out
  refine exec_atAF (b15_in_code.trans hp.1 (by decide)) i15.run (noS_wf st5.data)
    (fun _ h ↦ by rw [hx6] at h; cases h) (envIn_regs trivial) (hpc5.trans (by rw [Nat.add_assoc, b14_next]))
    (noS_match st5.data) fun st6 hm6 hpc6 ↦ ?_
  rw [hx6] at hpc6
  have hd6 : st6.data.dmem = st4.data.dmem :=
    (hm6.dmem_eq (noS_wf _) hmem6).trans (hm5.dmem_eq (noS_wf _) hmem5)
  have hreg6 : ∀ r, r ≠ .rcx → r ≠ .rdx → reg st6.data r = reg st4.data r := fun r h1 h2 ↦
    (noS_reg hm6 hk6 (all_ne2 h1 h2)).trans (noS_reg hm5 hk5 (by
      simp only [List.all_cons, List.all_nil, Bool.and_true]; exact bne_of_ne h1))
  have hrcx5' : reg st5.data .rcx = BitVec.ofNat 64 1584 := by
    rw [NativeRustcX64.reg, hm5.regs .rcx _ hrcx5]; rfl
  have hrbx5 : reg st5.data .rbx = W := (noS_reg hm5 hk5 (by decide)).trans
    ((hreg4 .rbx (by decide) (by decide)).trans ((hreg3 .rbx (by decide) (by decide)).trans hrbx))
  have hrcx6 : reg st6.data .rcx = BitVec.ofNat 64 (1587 + 4 * 0) := by
    rw [NativeRustcX64.reg, hm6.regs .rcx _ hrcx6]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 3) (reg st5.data .rcx) = _
    simp only [BinOp.apply, low_W64, ext_W64, hrcx5']
    rfl
  have hrdx6 : reg st6.data .rdx = W + BitVec.ofNat 64 (24 * (1584 + 4 * 0) + 0) := by
    rw [NativeRustcX64.reg, hm6.regs .rdx _ hrdx6]
    show BinOp.apply .add .W64 (reg st5.data .rbx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (reg st5.data .rcx) (BinOp.apply .mul .W64 (reg st5.data .rcx) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64, hrcx5', hrbx5]
    rfl
  have hrax6 : reg st6.data .rax = buf := (hreg6 .rax (by decide) (by decide)).trans
    ((hreg4 .rax (by decide) (by decide)).trans ((hreg3 .rax (by decide) (by decide)).trans hrax))
  obtain ⟨hx16, hout16⟩ := s16_out
  refine (sca_loop (d0 := st.data.dmem) (b16_in_code.trans hp.1 (by decide)) (hx16 ▸ s16.run)
    (label_16_eq hp) rfl hout16 (by unfold NoWrap at hWN ⊢; omega) hbN
    (by unfold Apart at hap ⊢; omega)
    (fun p h ↦ hWR p (by unfold InRange at h ⊢; omega)) hBR 3 0 rfl st6
    (hpc6.trans (by rw [Nat.add_assoc, b15_next])) hrdx6 hrcx6 hrax6
    (by rw [hd6]; exact fun x hx ↦ hk4 _ (hd3 ▸ hWM x (by omega)))
    (by rw [hd6]; exact fun x hx ↦ hk4 _ (hd3 ▸ hbM x hx))
    (by rw [hd6]; simpa using hso4) (by rw [hd6]; exact hw4)).monoR
    fun st7 ⟨hpc7, hreg7, hk7, hso7, hw7, hdf7⟩ ↦ .inr ⟨hb0, ?_, fun r h1 h2 h3 ↦ ?_, ?_, hso7, hw7, ?_⟩
  · rw [hpc7, Nat.add_assoc, b16_next]
  · rw [hreg7 r h1 h2 h3, hreg6 r h1 h2, hreg4 r (by rintro rfl; exact h2 rfl) (by rintro rfl; exact h1 rfl),
      hreg3 r h1 h2]
  · intro a ha
    rw [← hd3] at ha
    exact hk7 a (by rw [hd6]; exact hk4 a ha)
  · exact hdf7.trans (hm6.df.trans (hm5.df.trans (hdf4.trans (hm3.df.trans (hm2.df.trans hm1.df)))))

end

end ProverX64V3Clmul.KeccakGkr.Skip
