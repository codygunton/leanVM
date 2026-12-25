module

public import ProverX64V3Clmul.Ntt.Gathered.ScrSteps
public import ProverX64V3Clmul.Ntt.Transpose.Zero
public meta import ProverX64V3Clmul.Ntt.Gathered.ScrWalks

/-!
# `GatheredPass::run`'s task closure: the scratch borrowed and its lines grown

`c27_c87`: the borrow (the flag `-1`), then the lines: `8 · len` words at least the scratch's `total` need
nothing; else the line count grows to `need = ⌈total / 8⌉`, by `do_reserve_and_handle` when it exceeds the
capacity (`c27_next`, which may stop on a failed allocation), then `memset` on all new lines but the last
(`c52_next`) and two stores on the last (`c71_c87`). At `c87` the scratch is borrowed and its lines hold the
scratch's words (`P87`).

`Ok.release`: the borrow's end, a leaf that adds `1` to the flag, leaves the scratch free.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.RunClosure0
open ProverX64V3Clmul.Ntt (ScrCtx RtIn RtNow rtNow_iff ScratchF hdrOf block_hdrOf inRegions_hdrOf cell8_sub not_cell8)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one load_usize add_ofNat_zero ofNat_toNat'
  mul_ofNat)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym reserveLbl reserveLbl_eq wordAt_of_write wordAt_m1 inLim_pair
  shl6_eval shl3_eval and31 not_add_ofNat m64_add)
open ProverAsm.Statement.TranscriptTier (BlocksLive)
open ProverAsm.Statement.RawVec (ReserveSpecFor ReservePreFor)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

namespace GCtx

variable (x : GCtx)

/-- The lines the scratch needs: `⌈total / 8⌉`. -/
def need : Nat := (x.total + 7) / 8

section
variable [Kraken.Labels]

/-- **The claim along the lines' growth**: the regions' ghosts, the table and the scratch's words, the scratch
borrowed, its length `len` below the lines needed, and `Q` of its lines, its length and the ghosts. -/
def Grow (Q : BitVec 64 × Nat → Nat → (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ x.Keep g ∧ ∃ l len, x.RunG D0 l len busy d ∧ len < x.need ∧ x.need ≤ l.2 ∧ Q l len g

/-- After `do_reserve_and_handle` (`c1608`): ghosts `40` the length, `41` the lines to add, `48` the lines
needed. -/
def P1608 : (Nat → BitVec 64) → MachineData → Prop :=
  x.Grow fun _ len g ↦ g 40 = BitVec.ofNat 64 len ∧ g 41 = BitVec.ofNat 64 (x.need - len) ∧
    g 48 = BitVec.ofNat 64 x.need

/-- The lines' growth (`c52`): and ghost `43`, the length read again. -/
def P52 : (Nat → BitVec 64) → MachineData → Prop :=
  x.Grow fun _ len g ↦ g 40 = BitVec.ofNat 64 len ∧ g 41 = BitVec.ofNat 64 (x.need - len) ∧
    g 48 = BitVec.ofNat 64 x.need ∧ g 43 = BitVec.ofNat 64 len

/-- After `memset` (`c65`): ghost `42` the lines' buffer. -/
def P65 : (Nat → BitVec 64) → MachineData → Prop :=
  x.Grow fun l len g ↦ g 41 = BitVec.ofNat 64 (x.need - len) ∧ g 43 = BitVec.ofNat 64 len ∧ g 42 = l.1

/-- The last new line (`c71`): its address (ghost `44`), its index (`45`). -/
def P71 : (Nat → BitVec 64) → MachineData → Prop :=
  x.Grow fun l _ g ↦ g 44 = l.1 + BitVec.ofNat 64 (64 * (x.need - 1)) ∧ g 45 = BitVec.ofNat 64 (x.need - 1)

/-- **The slices' checks** (`c87`): the scratch borrowed, its lines (ghost `46` their words) long enough. -/
def P87 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  x.Gh g ∧ x.Keep g ∧ ∃ l len, x.RunG D0 l len busy d ∧ x.total ≤ 8 * len ∧ g 46 = BitVec.ofNat 64 (8 * len)

end

end GCtx

end

public section

/-! ## The lines' tests, as numbers -/

section
variable [Kraken.Labels]

/-- `⌈c / 8⌉`, as the code computes it from ghost `27`: `c / 8`, plus one unless `8` divides `c`. -/
theorem needS_eval {env : Env} {c : Nat} (h27 : env.vars 27 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) :
    needS.eval env = BitVec.ofNat 64 ((c + 7) / 8) := by
  have hS : BinOp.apply .shr .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (c / 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
    change ((BitVec.ofNat 64 c) >>> 3).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h7 : (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 7)).toNat =
      c % 8 := by
    simp only [BinOp.apply, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, Width.bits,
      BitVec.toNat_ofNat]
    rw [show (7 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hcond : (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 27)) (.lit 7)) (.lit 1)).eval env =
      decide (c % 8 = 0) := by
    show CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env.vars 27)) (BitVec.ofNat 64 7))
      (BitVec.ofNat 64 1) = _
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rw [h27, h7, show (BitVec.ofNat 64 1).toNat = 1 from rfl]
    exact decide_eq_decide.mpr (by omega)
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (env.vars 27) (BitVec.ofNat 64 3))
    (BitVec.ofNat 64 18446744073709551615))
    (if (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 (.var 27)) (.lit 7)) (.lit 1)).eval env then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hcond, h27, hS]
  simp only [BinOp.apply, low_W64, ext_W64]
  by_cases h0 : c % 8 = 0
  · have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = y := by
      intro y; bv_omega
    simp only [h0, decide_true, ↓reduceIte]
    rw [e]
    congr 1
    omega
  · have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 0 =
        y + BitVec.ofNat 64 1 := by
      intro y; bv_omega
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [e, ← BitVec.ofNat_add]
    congr 1
    omega

/-- `a < b`, unsigned, of two numbers. -/
theorem ult_eval {env : Env} {a b : Sym} {m n : Nat} (ha : a.eval env = BitVec.ofNat 64 m)
    (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 a b).eval env = decide (m < n) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, ha, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt hn]

/-- `a = b` of two numbers. -/
theorem eq_eval {env : Env} {a b : Sym} {m n : Nat} (ha : a.eval env = BitVec.ofNat 64 m)
    (hb : b.eval env = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (m = n) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, ha, hb]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this
  · exact fun h ↦ by rw [h]

/-- `a - b` of two numbers, `b ≤ a`. -/
theorem sub_eval {env : Env} {a b : Sym} {m n : Nat} (ha : a.eval env = BitVec.ofNat 64 m)
    (hb : b.eval env = BitVec.ofNat 64 n) (h : n ≤ m) (hm : m < 2 ^ 64) :
    (Sym.bin .sub .W64 a b).eval env = BitVec.ofNat 64 (m - n) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb]
  show (BitVec.ofNat 64 m - BitVec.ofNat 64 n : BitVec 64) = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show m - n < 2 ^ 64 by omega)]
  omega

/-- `a + b` of two numbers. -/
theorem add_eval {env : Env} {a b : Sym} {m n : Nat} (ha : a.eval env = BitVec.ofNat 64 m)
    (hb : b.eval env = BitVec.ofNat 64 n) : (Sym.bin .add .W64 a b).eval env = BitVec.ofNat 64 (m + n) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ha, hb]
  exact (BitVec.ofNat_add ..).symm

/-- `a * 8` of a number. -/
theorem mul8_eval {env : Env} {a : Sym} {m : Nat} (ha : a.eval env = BitVec.ofNat 64 m) :
    (Sym.bin .mul .W64 a (.lit 8)).eval env = BitVec.ofNat 64 (8 * m) := by
  show BinOp.apply .mul .W64 (a.eval env) (BitVec.ofNat 64 8) = _
  rw [ha, mul_ofNat, Nat.mul_comm]

end

namespace GCtx

section
variable [Host] {x : GCtx} {k : Nat} (hx : x.Ok)
include hx

omit [Host] hx in
/-- An edge that sets none of the kept ghosts keeps the table and the scratch's words. -/
theorem Keep.gOf [Kraken.Labels] {g : Nat → BitVec 64} (h : x.Keep g) {σ : List (Nat × Sym)}
    (hσ : σ.lookup 26 = none ∧ σ.lookup 27 = none) {env : Env} (henv : env.vars = g) : x.Keep (Cfg.gOf σ env) :=
  ⟨by rw [gOf_none hσ.1, henv]; exact h.1, by rw [gOf_none hσ.2, henv]; exact h.2⟩

/-- **A write in the cell** (and the frame) keeps the claim, given the scratch after it. -/
theorem Ok.run_cell {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f len' f' : Nat} {d d' : MachineData}
    (h : x.RunG D l len f d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratch x.m0 x.S p ∨ InRange x.cell0 scratchCellBytes p) (hdf : d'.df = d.df)
    (hF : ScratchF d'.dmem x.cell0 l f' len') : x.RunG D l len' f' d' :=
  hx.run_to h (RtIn.frame' hx.scr h.rtIn hk hs
    (fun p hp ↦ (hW p hp).elim (fun h ↦ .inl (hx.scratch_ret h)) fun h ↦ .inr (.inr h)) hF) hk hs
    (fun p hp ↦ (hW p hp).imp_right .inl) (hdf.trans h.df)

omit [Host] hx in
/-- A byte of the cell in a range of it. -/
theorem cell_lim_off {env : Env} {r : Nat} {c : BitVec 64} (hb : env.regions[r]? = some (c, 40))
    (hnw : NoWrap c scratchCellBytes) {o e i : Nat} (hi : i < 40)
    (h : InLim env [(r, o, e)] (c + BitVec.ofNat 64 i)) : o ≤ i ∧ i < e := by
  obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb] at hb'
  cases hb'
  unfold NoWrap scratchCellBytes at hnw
  rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at h1 h2
  dsimp only at h1 h2
  omega

/-- **The flag written**: a leaf that writes the frame and the flag. -/
theorem Ok.run_flag {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f f' : Nat} {d d' : MachineData}
    (h : x.RunG D l len f d) {env : Env} (hb0 : env.regions[0]? = some (x.fb, 568))
    (hb5 : env.regions[5]? = some (x.cell0, 40)) (hk : Kept d.dmem d'.dmem) {o e : Nat} (he : e ≤ 560)
    (hs : SameOutside d.dmem d'.dmem (InLim env [(0, o, e), (5, 0, 8)])) (hdf : d'.df = d.df)
    (hflag : WordAt d'.dmem x.cell0 8 f') : x.RunG D l len f' d' := by
  obtain ⟨_, -, hF, -⟩ := id h.rtIn
  have hW : ∀ p, InLim env [(0, o, e), (5, 0, 8)] p → scratch x.m0 x.S p ∨ InRange x.cell0 scratchCellBytes p :=
    fun p hp ↦ hx.lim_two hb0 hb5 ⟨rfl, he⟩ ⟨rfl, by decide⟩ hp
  refine hx.run_cell h hk hs hW hdf (hF.setFlag hk hs (fun i h8 hi hR ↦ ?_) hflag)
  rcases inLim_pair hR with h' | h'
  · exact hx.cell_stack (inRange_add' hi) (hx.scratch_ret (hx.lim_frame hb0 (lim := [(0, o, e)])
      (fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact ⟨rfl, he⟩) h'))
  · have := cell_lim_off hb5 hx.cell_nw hi h'
    omega

/-- **The borrow's end**: a leaf that adds `1` to the flag and writes nothing else leaves the scratch free. -/
theorem Ok.release {D : Nat → Nat → Prop} {A : Cut2} (hA : A.rs = rsG) {g : Nat → BitVec 64} (hg : x.Gh g)
    {l : BitVec 64 × Nat} {len : Nat} {d d' : MachineData} (hrun : x.RunG D l len busy d)
    (hwf : (A.envAt k g d).WFRo) {S : SState} (hm : Match (A.envAt k g d) S d')
    (hwi : writesWithin S [(5, 0, 8)] = true)
    (hfl : ∀ i < 8, findWrite 5 i S.mem = some (.bin .add .W64 (.load 5 0 8) (.lit 1), i)) :
    x.RunG D l len 0 d' := by
  let env := A.envAt k g d
  have hR : x.RegAt A g rsG := regAt_of (by rw [hA]; decide) hg.addr
  have hb5 : env.regions[5]? = some (x.cell0, 40) := hR 5 (21, 40) rfl
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  have hk := hm.kept_ro hwf
  have hW := hm.sameOutside_within hwf hwi
  have hv : (Sym.bin .add .W64 (.load 5 0 8) (.lit 1)).eval env = 0#64 := by
    rw [add_eval (a := .load 5 0 8) (cell_loads (env := env) hb5 hF).1 (n := 1) rfl]
    decide
  have hflag : WordAt d'.dmem x.cell0 8 0 := by
    have h := wordAt_of_write (hm.bytesAt_write hb5 (o := 0) (n := 8) (by decide)
      fun i hi ↦ by rw [Nat.zero_add]; exact hfl i hi)
    rwa [hv, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  exact hx.run_cell hrun hk hW (fun p hp ↦ .inr (hx.lim_cell hb5 (by decide) hp)) hm.df
    (hF.setFlag hk hW (fun i h8 hi hR ↦ by
      have := cell_lim_off hb5 hx.cell_nw hi hR
      omega) hflag)

/-! ## The borrow and the reserve -/

/-- **`do_reserve_and_handle`'s call** from the borrow (`w27`'s third leaf), to `c1608` or a stop. -/
theorem c27_reserve (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c27 x.PFree g st)
    {l : BitVec 64 × Nat} {len : Nat} (hrun : x.RunG D0 l len 0 st.data) (hln : len < x.need) (hcl : l.2 < x.need)
    (hneed : needS.eval (c27.envAt k g st.data) = BitVec.ofNat 64 x.need) {st1 : MachineState}
    (hm : Match (c27.envAt k g st.data) w27.S2 st1.data) (hrun1 : x.RunG D0 l len busy st1.data)
    (hpc : Stop.Ok (c27.envAt k g st.data) k st1 (.call reserveLbl 1608)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 fsz x.Out NoH c1608 x.P1608 g' st') ∨ AtStop st') st1 := by
  obtain ⟨hgh, hkeep, -⟩ := hA.p
  let env := c27.envAt k g st.data
  have hR : x.RegAt c27 g rsG := regAt_of (by decide) hgh.addr
  have hb0 : env.regions[0]? = some (x.fb, 568) := hR 0 (17, 568) rfl
  have hb5 : env.regions[5]? = some (x.cell0, 40) := hR 5 (21, 40) rfl
  obtain ⟨_, -, hF0, -⟩ := id hrun.rtIn
  obtain ⟨-, -, -, hl24⟩ := cell_loads (env := env) hb5 hF0
  obtain ⟨σ, hrt, hF, hot, hRt, hh⟩ := id hrun1.rtIn
  have hcnw : NoWrap x.cell0 scratchCellBytes := hx.cell_nw
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hl64 : l.2 < 2 ^ 64 := by omega
  have ht := hx.words_le
  have hn64 : x.need < 2 ^ 64 := by unfold need; omega
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0, r80⟩ := w27_2_regs
  have hrsp := call_rsp hb0 hm rsp0
  have hrdi : reg st1.data .rdi = x.cell0 + 8#64 := (hm.regs .rdi _ rdi0).trans (by
    show g 21 + BitVec.ofNat 64 8 = _
    rw [hgh.2.2.2.2.2.1])
  have hrsiN : (reg st1.data .rsi).toNat = len := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi0]
    show (env.load 5 24 8).toNat = _
    rw [hl24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (Sym.bin .sub .W64 needS (.load 5 24 8)).eval env = BitVec.ofNat 64 (x.need - len) :=
    sub_eval hneed hl24 (by omega) hn64
  have hrdxN : (reg st1.data .rdx).toNat = x.need - len := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨-, hpre, hown⟩ := hx.pre_call hrt hRt hrun1.kept hrsp
  have hcapN : (hdrOf l).cap.toNat = l.2 := by
    show (BitVec.ofNat 64 l.2).toNat = l.2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
  have hbo : (hdrOf l).block lineBytes = if l.2 = 0 then [] else [lineBlock l] := block_hdrOf hl64
  have hlo := fun p (hp : InRange (lineBlock l).1 (lineBlock l).2 p) ↦ hx.line_rt hrun1.rtIn hp
  have cel : ∀ i < 16, InRange x.cell0 scratchCellBytes (x.cell0 + 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ cell8_sub hcnw (inRange_add' hi)
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hsc := hx.sc
  have e2 : (rspOf st1.data - BitVec.ofNat 64 x.Sc).toNat = (rspOf x.m0).toNat - 512 - x.Sc := by
    have e1 : (rspOf st1.data).toNat = (rspOf x.m0).toNat - 512 := by
      rw [hrsp]; exact hx.rsp_sub (n := 512) (by omega)
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.Sc < 2 ^ 64 by omega), e1]
    omega
  have stk : ∀ j < x.Sc + 8, scratchRet x.m0 x.S (rspOf st1.data - BitVec.ofNat 64 x.Sc + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      rw [hx.scratchRet_iff, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), e2]
      omega
  have hpreR : ReservePreFor lineBytes lineBytes true x.rt x.Sc σ (hdrOf l) st1.data := by
    have nw1 : NoWrap (x.cell0 + 8#64) 16 := by
      unfold NoWrap scratchCellBytes at *
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    have nw2 : NoWrap (rspOf st1.data - BitVec.ofNat 64 x.Sc) (x.Sc + 8) := by unfold NoWrap; rw [e2]; omega
    have ap12 : Apart (x.cell0 + 8#64) 16 (rspOf st1.data - BitVec.ofNat 64 x.Sc) (x.Sc + 8) :=
      apart_of_ne (by decide) (by omega) fun i hi j hj he ↦ hx.cell_stack (cel i hi) (he ▸ stk j hj)
    refine ⟨hrun1.df, hpre, ?_, ?_, ?_, fun _ ↦ ⟨?_, ?_⟩, ?_, fun p hp ↦ ?_, fun s hs i hi hin ↦ ?_⟩
    · rw [hrdi]
      refine ⟨by rw [hcapN]; exact hF.2.1, ?_⟩
      rw [BitVec.add_assoc]
      exact hF.2.2.1
    · rw [hrsiN, hcapN]; exact hlenl
    · show BlocksLive σ st1.data.dmem ((hdrOf l).block lineBytes)
      rw [hbo]
      split
      · intro b hb; exact absurd hb List.not_mem_nil
      · next hl0 =>
        intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        have hlv := (hRt.1 0 hx.T_pos).1
        rw [show x.scr.linesW l 0 = l from ScrCtx.linesW_self (x := x.scr) (l := l)] at hlv
        exact ⟨hlv (by omega), hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.1⟩
    · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rcx0]; rfl
    · rw [show reg st1.data .r8 = _ from hm.regs .r8 _ r80]; rfl
    · rw [hrdi]
      show ProverAsm.Statement.TranscriptTier.Disjoint
        ((x.cell0 + 8#64, 16) :: (rspOf st1.data - BitVec.ofNat 64 x.Sc, x.Sc + 8) :: (hdrOf l).block lineBytes)
      rw [hbo]
      split
      · refine ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr ap12⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact nw1
        · exact nw2
      · next hl0 =>
        have hlp : 0 < lineBytes * l.2 := by unfold lineBytes; omega
        have lin : ∀ j < lineBytes * l.2, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 j) :=
          fun j hj ↦ inRange_add' hj
        refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun r hr ↦ ?_)
          (List.Pairwise.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _))⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact nw1
          · exact nw2
          · exact hF.2.2.2.2.2.2.1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ap12
          · exact apart_of_ne (Nat.succ_pos _) hlp fun i hi j hj he ↦
              hx.cell_rtMem (cel i hi) (he ▸ (hlo _ (lin j hj)).1)
        · rw [List.mem_singleton] at hr
          subst hr
          exact apart_of_ne (by omega) hlp fun i hi j hj he ↦ hx.stack_rtMem (stk i hi) (he ▸ (hlo _ (lin j hj)).1)
    · rw [hrdi] at hp
      obtain ⟨b, hb, hp⟩ := hp
      rw [List.mem_singleton] at hb
      subst hb
      exact fun ho ↦ hx.cell_rtMem (cell8_sub hcnw hp) (hown p ho)
    · rw [hrdi] at hin
      exact ((hx.tls 0 hx.T_pos).2.2.2 _ (cell8_sub hcnw hin)).2.1 s hs i hi (inRange_one.mpr rfl)
  rw [reserveLbl_eq] at hpc
  let clim : List (Nat × Nat × Nat) := [(0, 0, 48), (5, 8, 24)]
  have hcl8 : ∀ a, InRange (x.cell0 + 8#64) 16 a → InLim env clim a := fun a h ↦ by
    unfold NoWrap scratchCellBytes at hcnw
    have e : (x.cell0 + 8#64).toNat = x.cell0.toNat + 8 := NativeRustcX64.Sym.toNat_add_ofNat _ 8 (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
    exact ⟨(5, 8, 24), by simp [clim], x.cell0, 40, hb5, by dsimp only; omega, by dsimp only; omega⟩
  have hgh' : x.Gh (gC σ1608 [] [] env st1.data) := hgh.gOf (σ := σ1608) (by decide) rfl
  refine (At2.callS (Stp := AtStop) (H' := NoH) (P' := x.P1608) hA hm hpc (hres σ (hdrOf l)) hpreR rfl
    (σ := σ1608) (res := []) (resM := []) (p := 9) (lim := [(0, 48, 224), (5, 0, 8)]) (clim := clim) (cp := [])
    (Rc := fun a ↦ (x.Rt0 a ∨ scratch st1.data x.Sc a) ∧ ¬ InLim env clim a) w27_2
    fun st2 hq ↦ ?_).mono fun st' h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  obtain ⟨σ', h', hpost, hraw, hroom, -, hal', hbl', -, hlive, hmv, hno, -, hhk, hdf2⟩ := hq
  rw [hrdi] at hpost hraw hno
  rw [hrsiN, hrdxN] at hroom
  have hsc1 : ∀ p, scratch st1.data x.Sc p → scratch x.m0 x.S p := fun p hp ↦
    (hx.callee_stk (n := 512) hrsp (by omega) hp).1
  have hr2 : RtIn x.scr st2.data (h'.ptr, h'.cap.toNat) len busy :=
    RtIn.of_reserve hx.scr hrt hF hot hRt hrun1.kept hh (fun p hp ↦ hx.scratch_ret (hsc1 p hp)) hpost hraw
      (by omega) (by omega) hal' hbl' hlive hmv hno hhk
  have hline : ∀ a, ProverAsm.Statement.TranscriptTier.InRegions ((hdrOf l).block lineBytes) a → x.Rt0 a :=
    fun a h ↦ (hlo a (inRegions_hdrOf h)).1
  have hrun2 : x.RunG D0 (h'.ptr, h'.cap.toNat) len busy st2.data := by
    refine hx.run_to hrun1 hr2 hpost.1.2 (post_same hpost hrun1.kept hown (W := InRange (x.cell0 + 8#64) 16)
      fun p hp ↦ hp.elim .inr fun h ↦ .inl (hline p h)) (fun p hp ↦ ?_) hdf2
    rcases hp with h | h | h
    · exact .inr (.inr h)
    · exact .inl (hsc1 p h)
    · exact .inr (.inl (cell8_sub hcnw h))
  refine ⟨hx.callEff hR (by decide) (by decide) rfl (by simp [clim]) (S' := x.Sc) (by omega) hrsp
      (post_same hpost hrun1.kept hown fun p hp ↦ hp.elim (fun h ↦ .inr (hcl8 p h)) fun h ↦ .inl (hline p h))
      hpost.1.2 hpost.1.1,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    aliases (c := c1608) rfl hgh' (hx.runG_inv hrun2), fun q hq ↦ by simp [c1608, base] at hq, fun a h ↦ ?_,
    ⟨hgh', hkeep.gOf (σ := σ1608) (by decide) rfl, _, len, hrun2, hln, by show x.need ≤ h'.cap.toNat; omega,
      hl24, hsub, hneed⟩⟩
  rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w27_2_cov (fun _ h ↦ h) a h with h | h
  · exact .inl h
  · exact h.elim

/-- **After `do_reserve_and_handle`** (`c1608` to `c52`): the length read again. -/
theorem c1608_c52 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c1608 x.P1608 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 fsz x.Out NoH c52 x.P52 g' st') st := by
  obtain ⟨hgh, hkeep, l, len, hrun, hln, hnl, g40, g41, g48⟩ := hA.p
  let env := c1608.envAt k g st.data
  have hR : x.RegAt c1608 g rsG := regAt_of (by decide) hgh.addr
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  obtain ⟨-, -, -, hl24⟩ := cell_loads (env := env) (hR 5 (21, 40) rfl) hF
  refine At2.walk hp hA w1608 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk := hm.kept_ro hA.wf
  have hrun' := hx.run_frame (hR 0 (17, 568) rfl) hrun hk (hm.sameOutside_within hA.wf (wi_edge w1608_0))
    (by decide) hm.df
  let σ : List (Nat × Sym) := [(43, .load 5 24 8)]
  have hgh' : x.Gh (gOf σ env) := hgh.gOf (by decide) rfl
  exact .done _ ⟨gOf σ env, hA.next (S := w1608.S0) (B := c52) (σ := σ) (p := 9) (lim := []) hm hpc w1608_0
    (fresh2_none (by decide)) (aliases (c := c52) rfl hgh' (hx.runG_inv hrun'))
    (fun q hq ↦ by simp [c52, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w1608_0_cov (fun _ h ↦ h))
    ⟨hgh', hkeep.gOf (by decide) rfl, l, len, hrun', hln, hnl, g40, g41, g48, hl24⟩⟩

/-- **The borrow and the lines' tests** (`c27`): the lines long enough (`c87`), or the lines needed within the
capacity (`c52`), grown by `do_reserve_and_handle` when they were not, or a stop. -/
theorem c27_next (hp : Placed code k) (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c27 x.PFree g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k x.m0 fsz x.Out NoH c87 x.P87 g' st') ∨
      (∃ g', At2 k x.m0 fsz x.Out NoH c52 x.P52 g' st') ∨ AtStop st') st := by
  obtain ⟨hgh, hkeep, l, len, hrun⟩ := hA.p
  let env := c27.envAt k g st.data
  have hR : x.RegAt c27 g rsG := regAt_of (by decide) hgh.addr
  have hb0 : env.regions[0]? = some (x.fb, 568) := hR 0 (17, 568) rfl
  have hb5 : env.regions[5]? = some (x.cell0, 40) := hR 5 (21, 40) rfl
  obtain ⟨_, -, hF, -⟩ := id hrun.rtIn
  obtain ⟨-, hl8, -, hl24⟩ := cell_loads (env := env) hb5 hF
  have hnw : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have ht := hx.words_le
  have h27 : env.vars 27 = BitVec.ofNat 64 x.total := hkeep.2
  have hneed : needS.eval env = BitVec.ofNat 64 x.need := needS_eval h27 (by omega)
  have hn64 : x.need < 2 ^ 64 := by unfold need; omega
  have hnd : x.need = (x.total + 7) / 8 := rfl
  -- the tests, as numbers
  have c1 : (SBool.cmp .ult .W64 (.bin .mul .W64 (.load 5 24 8) (.lit 8)) (.var 27)).eval env =
      decide (8 * len < x.total) := ult_eval (mul8_eval hl24) h27 (by omega) (by omega)
  have c2 : (SBool.cmp .ult .W64 needS (.load 5 24 8)).eval env = decide (x.need < len) :=
    ult_eval hneed hl24 hn64 (by omega)
  have c3 : (SBool.cmp .eq .W64 needS (.load 5 24 8)).eval env = decide (x.need = len) :=
    eq_eval hneed hl24 hn64 (by omega)
  have room : len < x.need → (SBool.cmp .ult .W64 (.bin .sub .W64 needS (.load 5 24 8))
        (.bin .sub .W64 (.load 5 8 8) (.load 5 24 8))).eval env = decide (x.need - len < l.2 - len) ∧
      (SBool.cmp .eq .W64 (.bin .sub .W64 needS (.load 5 24 8))
        (.bin .sub .W64 (.load 5 8 8) (.load 5 24 8))).eval env = decide (x.need - len = l.2 - len) := fun h ↦ by
    have e1 : (Sym.bin .sub .W64 needS (.load 5 24 8)).eval env = BitVec.ofNat 64 (x.need - len) :=
      sub_eval hneed hl24 (by omega) hn64
    have e2 : (Sym.bin .sub .W64 (.load 5 8 8) (.load 5 24 8)).eval env = BitVec.ofNat 64 (l.2 - len) :=
      sub_eval hl8 hl24 hlenl (by omega)
    exact ⟨ult_eval e1 e2 (by omega) (by omega), eq_eval e1 e2 (by omega) (by omega)⟩
  -- the borrow: the flag `-1`
  have hwr : ∀ {S : SState} {st' : MachineState}, Match env S st'.data →
      writesWithin S [(0, 48, 224), (5, 0, 8)] = true →
      (∀ i < 8, findWrite 5 i S.mem = some (.lit m1, i)) → x.RunG D0 l len busy st'.data := by
    intro S st' hm hwi hfl
    refine hx.run_flag hrun hb0 hb5 (hm.kept_ro hA.wf) (by decide) (hm.sameOutside_within hA.wf hwi) hm.df ?_
    refine wordAt_m1 (hm.bytesAt_write hb5 (o := 0) (n := 8) (v := .lit m1) (by decide) fun i hi ↦ ?_)
    rw [Nat.zero_add]
    exact hfl i hi
  have hfl : ∀ i < 8, findWrite 5 i w27.S0.mem = some (.lit m1, i) ∧ findWrite 5 i w27.S2.mem = some (.lit m1, i) ∧
      findWrite 5 i w27.S3.mem = some (.lit m1, i) := fun i hi ↦ by
    have h := List.all_eq_true.mp w27_flag i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have nt : ∀ {a : SBool} {v : Bool}, a.not.eval env = v → a.eval env = !v := fun {a v} h ↦ by
    have h' : (!a.eval env) = v := h
    rw [← h', Bool.not_not]
  refine At2.walk hp hA w27 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ?_), fun _ ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inl ?_)), trivial⟩
  · -- the lines long enough
    have h1 := nt hc.1
    rw [c1] at h1
    have h1' := of_decide_eq_false h1
    have hrun' := hwr hm (wi_edge w27_0) fun i hi ↦ (hfl i hi).1
    have hgh' : x.Gh (gOf σ87 env) := hgh.gOf (by decide) rfl
    exact ⟨gOf σ87 env, hA.next (S := w27.S0) (B := c87) (σ := σ87) (p := 9) (lim := [(0, 48, 224), (5, 0, 8)]) hm hpc
      w27_0 (fresh2_none (by decide)) (aliases (c := c87) rfl hgh' (hx.runG_inv hrun'))
      (fun q hq ↦ by simp [c87, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w27_0_cov (fun _ h ↦ h))
      ⟨hgh', hkeep.gOf (by decide) rfl, l, len, hrun', by omega, mul8_eval hl24⟩⟩
  · -- `need ≤ len` with `8 · len < total`: no run
    have h1 : ((SBool.cmp .ult .W64 needS (.load 5 24 8)).eval env ||
        (SBool.cmp .eq .W64 needS (.load 5 24 8)).eval env) = true := hc.1
    have h2 := nt hc.2.1
    rw [c2, c3] at h1
    rw [c1] at h2
    have h2' := of_decide_eq_true h2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    omega
  · -- past the capacity: `do_reserve_and_handle`
    have h2 : ((SBool.cmp .ult .W64 needS (.load 5 24 8)).eval env ||
        (SBool.cmp .eq .W64 needS (.load 5 24 8)).eval env) = false := hc.2.1
    rw [c2, c3] at h2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
    have hln : len < x.need := by omega
    have h1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 needS (.load 5 24 8))
          (.bin .sub .W64 (.load 5 8 8) (.load 5 24 8))).eval env &&
        !(SBool.cmp .eq .W64 (.bin .sub .W64 needS (.load 5 24 8))
          (.bin .sub .W64 (.load 5 8 8) (.load 5 24 8))).eval env) = true := hc.1
    rw [(room hln).1, (room hln).2] at h1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hrun1 := hwr hm (wi_call w27_2) fun i hi ↦ (hfl i hi).2.1
    refine Eventually.bind (c27_reserve hx hres hA hrun hln (by omega) hneed hm hrun1 hpc) fun _ h ↦ ?_
    rcases h with ⟨_, h⟩ | h
    · exact (c1608_c52 hx hp h).mono fun _ h ↦ .inr (.inl h)
    · exact .done _ (.inr (.inr h))
  · -- within the capacity
    have h2 : ((SBool.cmp .ult .W64 needS (.load 5 24 8)).eval env ||
        (SBool.cmp .eq .W64 needS (.load 5 24 8)).eval env) = false := hc.2.1
    rw [c2, c3] at h2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
    have hln : len < x.need := by omega
    have h1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 needS (.load 5 24 8))
          (.bin .sub .W64 (.load 5 8 8) (.load 5 24 8))).eval env &&
        !(SBool.cmp .eq .W64 (.bin .sub .W64 needS (.load 5 24 8))
          (.bin .sub .W64 (.load 5 8 8) (.load 5 24 8))).eval env) = false := hc.1
    rw [(room hln).1, (room hln).2] at h1
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h1
    have hrun' := hwr hm (wi_edge w27_3) fun i hi ↦ (hfl i hi).2.2
    have hgh' : x.Gh (gOf σ52 env) := hgh.gOf (by decide) rfl
    exact ⟨gOf σ52 env, hA.next (S := w27.S3) (B := c52) (σ := σ52) (p := 9) (lim := [(0, 48, 224), (5, 0, 8)]) hm hpc
      w27_3 (fresh2_none (by decide)) (aliases (c := c52) rfl hgh' (hx.runG_inv hrun'))
      (fun q hq ↦ by simp [c52, base] at hq) (covered_cov (ex := []) (fun _ _ ↦ rfl) w27_3_cov (fun _ h ↦ h))
      ⟨hgh', hkeep.gOf (by decide) rfl, l, len, hrun', hln, by omega, hl24, sub_eval hneed hl24 (by omega) hn64,
        hneed, hl24⟩⟩

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
