module

public import ProverAsm.Bus.X64.Balance.Build.Blocks
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Bus.X64.Balance.Build.CoordL

/-!
# `prove_balance`'s coordinates' loop (1094 to 1105): the terms' start

For a block with `n ≥ 1` coordinates the code allocates the terms' buffer (`malloc(48 n)`, 1093), sets up the terms'
`Vec` at `1392(%rsp)` (capacity `n`, the buffer, length `0`) and, for each coordinate `i` (1105, RBX `i - 1` on
entry), copies weight `i` to `272(%rsp)` and calls `push_terms` (1118) on the coordinate, the weight, the publics'
first column, the terms and the constant part at `2080(%rsp)`.

- `coords_vec`: a block's coordinates' `Vec`, the same buffer in every memory that keeps the inputs;
- `Q1105`: at the loop's head, past `i` coordinates: R13 weight `i`, R14 coordinate `i`, R15 `32 (n - i)`; the terms'
  buffer the newest block of `L`, `SQ` on the blocks before it; the terms so far in the buffer (`TermAt`);
- `e1094_1105`, `step_c1094`: the buffer's null check (`handle_alloc_error` at 1694, an allocation failure, not an
  internal panic) and the loop's start.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq mul_eq load_usize)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open ProverAsm.Transcript.X64Tier (LimbsAt)

@[expose] public section

/-- **The terms and the constant part after the first `i` coordinates** of side `s`'s block `b`: the model's
`push_terms` fold (`leafBlock`'s) from no terms and the side's `β`, coordinate `j` at the side's weight `j`, the
publics' first column the columns' count. -/
def termsAt (a : BalanceArgs) (s b i : Nat) : Array ProverAsm.Model.Bus.Leaves.Term × LeanVM.Parameters.E :=
  ((blkOf a s b).coords.zipIdx.take i).foldl
    (fun st ci => ProverAsm.Model.Bus.Leaves.pushTerms a.cols.length (wtOf a s ci.2) (toLC ci.1) st) (#[], betaOf a s)

theorem termsAt_zero (a : BalanceArgs) (s b : Nat) : termsAt a s b 0 = (#[], betaOf a s) := by
  simp only [termsAt, List.take_zero, List.foldl_nil]

/-- **The coordinates of side `s`'s block at `blk`** (block `b`): in every memory that keeps the inputs, the block's
`Vec` of its coordinates at `blk`, their buffer `cp`, not wrapping. -/
def CoordsIn (a : BalanceArgs) (m0 : MachineData) (s : Nat) (blk : BitVec 64) (b : Nat) (cp : BitVec 64) : Prop :=
  ∀ d, InputsKept a m0 d → VecAt d blk cp (blkOf a s b).coords.length ∧
    NoWrap cp (32 * (blkOf a s b).coords.length) ∧ CoordsAt d cp (blkOf a s b).coords

/-- **At the coordinates' loop's head** (1105) of side `s`'s block (RBP, ghost 32; R12, 33, the weights' count),
past `i` of its `n` coordinates: RBX (31) `i - 1`, R13 (34) weight `i`, R14 (35) coordinate `i` (from the block's
coordinates' buffer `cp`), R15 (36) `32 (n - i)`; the terms' `Vec` (capacity 1174, at least `n`; buffer 1175;
length 1176) its buffer the newest block of `L`, `SQ` on the blocks before it, its terms `ts` in the buffer; `ts`
and the constant part at `2080(%rsp)` (ghosts 1260 to 1262) the model's after the first `i` coordinates
(`termsAt`). -/
def Q1105 (a : BalanceArgs) (m0 : MachineData) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d => BF a s 32 33 g ∧ ∃ (L0 : List (BitVec 64 × Nat)) (i : Nat) (cp : BitVec 64) (ts : Array ProverAsm.Model.Bus.Leaves.Term),
    L = (g 1175, 48 * (g 1174).toNat) :: L0 ∧ SQ a L0 g ∧ 48 * (g 1174).toNat < 2 ^ 63 ∧
    (blkOf a s (g 32).toNat).coords.length ≤ (g 1174).toNat ∧ 1 ≤ (blkOf a s (g 32).toNat).coords.length ∧
    (blkOf a s (g 32).toNat).coords.length ≤ r9max ∧ i < (blkOf a s (g 32).toNat).coords.length ∧
    g 31 + 1#64 = BitVec.ofNat 64 i ∧ g 34 = g 1013 + BitVec.ofNat 64 (24 * i) ∧
    CoordsIn a m0 s (g 1004) (g 32).toNat cp ∧ g 35 = cp + BitVec.ofNat 64 (32 * i) ∧
    (g 36).toNat = 32 * ((blkOf a s (g 32).toNat).coords.length - i) ∧
    ts = (termsAt a s (g 32).toNat i).1 ∧ LimbsAt (termsAt a s (g 32).toNat i).2 g 1260 ∧
    (g 1176).toNat = ts.size ∧ ts.size ≤ (g 1174).toNat ∧
    ∀ j (h : j < ts.size), TermAt d.dmem (off (g 1175) (48 * j)) ts[j]

/-- **At `push_terms`' call** (1109) for coordinate `i`: as `Q1105` with RBX (31) `i`, region 7 (1413) weight `i`,
R13 (34) coordinate `i`, R14 (35) `32 (n - i)`, the terms and the constant part still `termsAt` after `i`. -/
def Q1109 (a : BalanceArgs) (m0 : MachineData) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d => BF a s 32 33 g ∧ ∃ (L0 : List (BitVec 64 × Nat)) (i : Nat) (cp : BitVec 64)
    (ts : Array ProverAsm.Model.Bus.Leaves.Term),
    L = (g 1175, 48 * (g 1174).toNat) :: L0 ∧ SQ a L0 g ∧ 48 * (g 1174).toNat < 2 ^ 63 ∧
    (blkOf a s (g 32).toNat).coords.length ≤ (g 1174).toNat ∧ (blkOf a s (g 32).toNat).coords.length ≤ 16 ∧
    i < (blkOf a s (g 32).toNat).coords.length ∧ g 31 = BitVec.ofNat 64 i ∧
    g 1413 = g 1013 + BitVec.ofNat 64 (24 * i) ∧
    CoordsIn a m0 s (g 1004) (g 32).toNat cp ∧ g 34 = cp + BitVec.ofNat 64 (32 * i) ∧
    (g 35).toNat = 32 * ((blkOf a s (g 32).toNat).coords.length - i) ∧
    ts = (termsAt a s (g 32).toNat i).1 ∧ LimbsAt (termsAt a s (g 32).toNat i).2 g 1260 ∧
    (g 1176).toNat = ts.size ∧ ts.size ≤ (g 1174).toNat ∧
    ∀ j (h : j < ts.size), TermAt d.dmem (off (g 1175) (48 * j)) ts[j]

/-- **After `push_terms`** (1119) for coordinate `i`: as `Q1109`, R13 (34) weight `i`, R14 (35) coordinate `i`, R15
(36) `32 (n - i)`, the terms and the constant part `termsAt` after `i + 1` coordinates. -/
def Q1119 (a : BalanceArgs) (m0 : MachineData) (s : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g d => BF a s 32 33 g ∧ ∃ (L0 : List (BitVec 64 × Nat)) (i : Nat) (cp : BitVec 64)
    (ts : Array ProverAsm.Model.Bus.Leaves.Term),
    L = (g 1175, 48 * (g 1174).toNat) :: L0 ∧ SQ a L0 g ∧ 48 * (g 1174).toNat < 2 ^ 63 ∧
    (blkOf a s (g 32).toNat).coords.length ≤ (g 1174).toNat ∧ (blkOf a s (g 32).toNat).coords.length ≤ 16 ∧
    i < (blkOf a s (g 32).toNat).coords.length ∧ g 31 = BitVec.ofNat 64 i ∧
    g 34 = g 1013 + BitVec.ofNat 64 (24 * i) ∧
    CoordsIn a m0 s (g 1004) (g 32).toNat cp ∧ g 35 = cp + BitVec.ofNat 64 (32 * i) ∧
    (g 36).toNat = 32 * ((blkOf a s (g 32).toNat).coords.length - i) ∧
    ts = (termsAt a s (g 32).toNat (i + 1)).1 ∧ LimbsAt (termsAt a s (g 32).toNat (i + 1)).2 g 1260 ∧
    (g 1176).toNat = ts.size ∧ ts.size ≤ (g 1174).toNat ∧
    ∀ j (h : j < ts.size), TermAt d.dmem (off (g 1175) (48 * j)) ts[j]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- `x << 5` at 64 bits, `32 x` below `2^64`. -/
theorem shl5_apply (x : BitVec 64) (h : 32 * x.toNat < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 5)).toNat = 32 * x.toNat := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, low, ext, hs, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

omit [Host] in
private theorem usizeAt_unique' {d : DataMem} {x : BitVec 64} {m n : Nat} (hm : UsizeAt d x m) (hn : UsizeAt d x n) :
    m = n := by
  have := congrArg BitVec.toNat ((LayoutTables.word_of_usizeAt hm).symm.trans (LayoutTables.word_of_usizeAt hn))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm.1, Nat.mod_eq_of_lt hn.1] at this

omit [Host] in
theorem blkOf_eq {s b : Nat} (hb : b < len a s) : blkOf a s b = (sideBs a s)[b] := by
  unfold blkOf; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]

/-- **Block `b`'s coordinates' `Vec`**: one buffer in every memory that keeps the inputs. -/
theorem coords_vec (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) (hb : b < len a s) :
    ∃ cp, CoordsIn a m0 s (sideP m0 s + BitVec.ofNat 64 (40 * b)) b cp := by
  have hblk : ∀ d, InputsKept a m0 d → BlockAt d (off (sideP m0 s) (40 * b)) (sideBs a s)[b] := fun d hd =>
    (side_blocks (pre_inputs h hd) hs).2 b hb
  obtain ⟨⟨cp, hv0, -⟩, -, -⟩ := hblk m0.dmem fun _ _ => rfl
  obtain ⟨cap0, -, h80, -⟩ := hv0
  obtain ⟨-, hin⟩ := side_range h hs (o := 40 * b + 8) (n := 8) (by decide) (by omega)
  refine ⟨cp, fun d hd => ?_⟩
  obtain ⟨⟨p, hv, hc⟩, -, -⟩ := hblk d hd
  have h8 : UsizeAt d (off (off (sideP m0 s) (40 * b)) 8) cp.toNat := LayoutTables.UsizeAt.of_eq h80 fun i hi => by
    have := hd _ (hin i hi)
    rw [← add_lit_add] at this
    exact this
  have hp : p = cp := by
    obtain ⟨cap, -, h8', -⟩ := hv
    exact BitVec.eq_of_toNat_eq (usizeAt_unique' h8' h8)
  subst hp
  rw [← blkOf_eq hb] at hv hc
  exact ⟨hv, hc⟩

omit [Host] in
theorem BF.keep {s : Nat} {g g' : Nat → BitVec 64} (h : BF a s 32 33 g) (h32 : g' 32 = g 32) (h33 : g' 33 = g 33)
    (hk : ∀ j ∈ keepB, g' j = g j) (hp : g' (ptrG s) = g (ptrG s)) (h1240 : g' (1240 + 8 * s) = g (1240 + 8 * s))
    (h1239 : g' (1239 + 8 * s) = g (1239 + 8 * s)) : BF a s 32 33 g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [h32]; exact h1, by rw [hk 1004 (by decide), hp, h32]; exact h2, by rw [h33, h1240]; exact h3,
    by rw [hk 1013 (by decide), h1239]; exact h4, by rw [hk 1020 (by decide)]; exact h5,
    by rw [hk 1029 (by decide), hp]; exact h6⟩

/-- **The terms' buffer to the coordinates' loop** (1094 to 1105): the buffer nonnull, the terms' `Vec` empty with
capacity `n`. -/
theorem e1094_1105 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1094 s)
      (BaseE rt S σ0 m0 a [7] (c1094 s) (Q1094 a s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1094 s) (.edge (c1105 s) 7 σo wo) lf = true) (hmiss : missesR [7] lf = true)
    (hc1 : condIn (.cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0)) false lf = true)
    (hg : hasG (c1094 s) (c1105 s) [] w1094vs lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1094 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1105 s) (BaseE rt S σ0 m0 a [] (c1105 s) (Q1105 a m0 s))
      (gOf (sigmaOf (c1094 s) (c1105 s) lf.S) ((c1094 s).envAt k g st.data)) st' := by
  set env := (c1094 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1094 s) (c1105 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1094vs → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (by
    simp only [w1094vs, List.mem_append, keepSV_mem j hj, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1094vs, keepBV, List.mem_append, this, true_or, or_true])
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hc := cond_of hl.2.1 hc1
  simp only [SBool.eval, Sym.eval, cmp_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self] at hc
  change (g 31 == BitVec.ofNat 64 0) = false at hc
  have hne : g 31 ≠ 0 := fun he => by rw [he] at hc; exact absurd hc (by decide)
  obtain ⟨-, -, σ1, L1, hst, -, -⟩ := hA.p
  have hb7 : env.base 7 = g 1412 :=
    Env.base_eq (show ((c1094 s).regions g)[7]? = some (g 1412, 40) by rw [Cut.regions_get]; rfl)
  refine edge_plain h hS hA rfl rfl rfl rfl rfl hok hmiss hl fun σ L _ _ hq => ?_
  rw [← hg']
  obtain ⟨hSQ, hBF, h1412, hn, h1, h2, h34, hL, hβ⟩ := hq
  obtain ⟨L', rfl, hSQ'⟩ := hL.resolve_left hne
  have hb := hBF.1
  have h1004 := hBF.2.1
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  obtain ⟨cp, hcp⟩ := coords_vec h hs hb
  rw [← hp, ← h1004] at hcp
  have e32 : g' 32 = g 32 := hv 32 (.var 32) (by simp [w1094vs])
  have e35 : g' 35 = cp := by
    rw [hv 35 (.load 7 8 8) (by simp [w1094vs])]
    obtain ⟨⟨cap, -, h8, -⟩, -⟩ := hcp env.mem0 hst.2.2.2
    have h8' : UsizeAt env.mem0 (env.base 7 + BitVec.ofNat 64 8) cp.toNat := by rw [hb7, h1412]; exact h8
    show env.load 7 8 8 = cp
    rw [load_usize h8', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e1174 : g' 1174 = g 35 := hv 1174 (.var 35) (by simp [w1094vs])
  refine ⟨BF.keep hBF e32
      (hv 33 (.var 33) (by simp [w1094vs])) hkB (hk _ hkm.1) (hk _ hkm.2.2.2.1) (hk _ hkm.2.2.1),
    L', 0, cp, #[], ?_, hSQ'.keep hk hlow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv 1175 (.var 31) (by simp [w1094vs]), e1174]; rfl
  · rw [e1174]; unfold r9max at h2; omega
  · rw [e1174, e32, hn]
  · rw [e32, ← hn]; exact h1
  · rw [e32, ← hn]; exact h2
  · rw [e32, ← hn]; exact h1
  · rw [hv 31 (.lit 18446744073709551615) (by simp [w1094vs])]
    show BitVec.ofNat 64 18446744073709551615 + 1#64 = BitVec.ofNat 64 0
    decide
  · rw [hv 34 (.var 1013) (by simp [w1094vs]), hkB 1013 (by decide)]
    show g 1013 = g 1013 + BitVec.ofNat 64 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [hkB 1004 (by decide), e32]; exact hcp
  · rw [e35, show BitVec.ofNat 64 (32 * 0) = 0#64 from rfl, BitVec.add_zero]
  · rw [hv 36 (.bin .shl .W64 (.var 35) (.lit 5)) (by simp [w1094vs]), e32, Nat.sub_zero, ← hn]
    show (BinOp.apply .shl .W64 (g 35) (BitVec.ofNat 64 5)).toNat = _
    rw [shl5_apply _ (by unfold r9max at h2; omega)]
  · rw [termsAt_zero]
  · rw [termsAt_zero]
    exact LimbsAt.of3 hβ (hv 1260 (.var 1260) (by simp [w1094vs])) (hv 1261 (.var 1261) (by simp [w1094vs]))
      (hv 1262 (.var 1262) (by simp [w1094vs]))
  · rw [hv 1176 (.lit 0) (by simp [w1094vs])]; rfl
  · exact Nat.zero_le _
  · intro j hj; exact absurd hj (Nat.not_lt_zero _)

omit [Host] in
theorem walk1094 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1094 s).i (c1094 s).S = some [l1, l2] ∧
    walkB (c1094 s) [.stop, .edge (c1105 s) 7] [l1, l2] = true ∧ leavesOk (w1094chk s) [l1, l2] = true
  | 0, _ => by
    have h1 := w1094_0_ok; have h2 := w1094_chk0; rw [w1094_0] at h1 h2; exact ⟨_, _, w1094_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1094_1_ok; have h2 := w1094_chk1; rw [w1094_1] at h1 h2; exact ⟨_, _, w1094_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1094_2_ok; have h2 := w1094_chk2; rw [w1094_2] at h1 h2; exact ⟨_, _, w1094_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- **The terms' buffer**: `handle_alloc_error` (the allocation failed), or the coordinates' loop. -/
theorem step_c1094 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1094 s)
      (BaseE rt S σ0 m0 a [7] (c1094 s) (WQB a s (Q1094 a s))) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1105 s)
        (BaseE rt S σ0 m0 a [] (c1105 s) (WQB a s (Q1105 a m0 s))) g' st') st := by
  obtain ⟨l1, l2, hrun, hw, hc⟩ := walk1094 s hs
  simp only [walkB, leavesOk, w1094chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨⟨⟨m2, c2⟩, g2⟩, f2⟩ := hc
  have h0 : (c1094 s).rs[0]? = some (17, fsz + 72) := by rw [show (c1094 s).rs = rsF ++ _ from rfl, rsF_eq]; rfl
  exact At2.walk hp hA hrun ⟨ret_stop h1 _ _, ret_edge h2 _ _, trivial⟩
    ⟨fun st' hl => (stop_ok hp hA h0 h1 hl).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, At2.wqbF h hS hA (fun hA0 => e1094_1105 h hS hs hA0 h2 m2 c2 g2 hl)
       (fun _ _ _ _ hq => hq.1.wts) h2 m2 hl f2
       (wv_keep g2 fun j hj => by simp only [w1094vs, List.mem_append, keepSV_mem _ (keepA_sub _ hj), or_true])
       (beta_keep g2 (by simp [w1094vs, keepBV, keepB]) (by simp [w1094vs, keepBV, keepB])
         (by simp [w1094vs, keepBV, keepB]))⟩), trivial⟩

omit [Host] in
/-- A term where memory agrees on its 48 bytes. -/
theorem termAt_keep {d d' : DataMem} {p : BitVec 64} {t : ProverAsm.Model.Bus.Leaves.Term} (h : TermAt d p t)
    (he : ∀ o < 48, d'.get? (p + BitVec.ofNat 64 o) = d.get? (p + BitVec.ofNat 64 o)) : TermAt d' p t := by
  have he' : ∀ k i, k + i < 48 → d'.get? (off p k + BitVec.ofNat 64 i) = d.get? (off p k + BitVec.ofNat 64 i) :=
    fun k i hki => by simp only [off]; rw [add_lit_add]; exact he _ hki
  obtain ⟨hs, hb⟩ := h
  refine ⟨?_, fun i hi => ?_⟩
  · rcases t with ⟨src, c⟩
    cases src <;> dsimp only at hs ⊢
    · exact ⟨LayoutTables.UsizeAt.of_eq hs.1 fun i _ => he i (by omega),
        LayoutTables.UsizeAt.of_eq hs.2 fun i _ => he' 8 i (by omega)⟩
    · exact ⟨LayoutTables.UsizeAt.of_eq hs.1 fun i _ => he i (by omega),
        LayoutTables.UsizeAt.of_eq hs.2.1 fun i _ => he' 8 i (by omega),
        LayoutTables.UsizeAt.of_eq hs.2.2 fun i _ => he' 16 i (by omega)⟩
    · exact LayoutTables.UsizeAt.of_eq hs fun i _ => he i (by omega)
  · have hl : i < 24 := by rwa [LayoutTables.E_toBytes_length] at hi
    rw [he' 24 i (by omega)]
    exact hb i hi

omit [Host] in
/-- **The terms in a buffer that is a block of `L`**, where memory agrees on the blocks' bytes. -/
theorem terms_keep {L : List (BitVec 64 × Nat)} {d d' : DataMem} {tp : BitVec 64} {cap : Nat}
    {ts : Array ProverAsm.Model.Bus.Leaves.Term} (hx : (tp, 48 * cap) ∈ L) (hnw : NoWrap tp (48 * cap))
    (hsz : ts.size ≤ cap) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q)
    (h : ∀ j (h : j < ts.size), TermAt d (off tp (48 * j)) ts[j]) :
    ∀ j (h : j < ts.size), TermAt d' (off tp (48 * j)) ts[j] := fun j hj =>
  termAt_keep (h j hj) fun o ho => hk _ ⟨_, hx, by
    unfold NoWrap at hnw
    simp only [off]
    rw [add_lit_add, toNat_add_ofNat _ _ (by omega)]
    omega, by
    unfold NoWrap at hnw
    simp only [off]
    rw [add_lit_add, toNat_add_ofNat _ _ (by omega)]
    omega⟩

omit [Host] in
theorem blkOf_mem {s b : Nat} (hb : b < len a s) : blkOf a s b ∈ sideBs a s := by
  rw [blkOf_eq hb]; exact List.getElem_mem hb

/-- **The coordinates' loop's head to `push_terms`' call** (1105 to 1109): weight `i` a region, in the weights' block
(`i < n ≤ 16`). -/
theorem e1105_1109 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    (hw : ∀ b ∈ sideBs a s, b.coords.length ≤ 16) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1105 s)
      (BaseE rt S σ0 m0 a [] (c1105 s) (Q1105 a m0 s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1105 s) (.edge (c1109 s) 7 σo wo) lf = true)
    (hfo : frameOnly lf = true) (hg : hasG (c1105 s) (c1109 s) [] w1105vs lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1105 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1109 s) (BaseE rt S σ0 m0 a [] (c1109 s) (Q1109 a m0 s))
      (gOf (sigmaOf (c1105 s) (c1109 s) lf.S) ((c1105 s).envAt k g st.data)) st' := by
  set env := (c1105 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1105 s) (c1109 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1105vs → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (by
    simp only [w1105vs, List.mem_append, keepSV_mem j hj, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1105vs, keepBV, List.mem_append, this, true_or, or_true])
  have hkT : ∀ j ∈ [1174, 1175, 1176], g' j = g j := fun j hj => hv j (.var j) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> simp [w1105vs, termV])
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hrs : (c1109 s).rs = rsF ++ [(1413, 24)] := rfl
  have hl8 : (c1109 s).rs.length = 8 := by rw [hrs, rsF_eq]; rfl
  have hreg7 : ((c1109 s).regions g')[7]? = some (g' 1413, 24) := by rw [Cut.regions_get, hrs, rsF_eq]; rfl
  have hlen : ∀ {r b m}, ((c1109 s).regions g')[r]? = some (b, m) → r < 8 := fun {r b m} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hl8]; omega)] at hb
      cases hb
  refine edge_stepE (XB := []) (bx := [120, 1144, 1224, 2088].map fun o => alignFactAt 0 o 16) h hS hA rfl rfl hrs
    (by rw [hrs, rsF_eq]; rfl) (by rw [hl8]; rfl) rfl hok (List.all_eq_true.mpr fun _ _ => rfl) hl
    fun σ L hs' hreg hq => ?_
  rw [← hg']
  obtain ⟨hBF, L0, i, cp, ts, hL, hSQ, hcap, hnc, h1, h2, hi, h31, h34, hcp, h35, h36, hT1, hT2, hts, hsz, hT⟩ := hq
  have hkeep := blk_kept h hS hA (by simpa using hreg) hs'.2.2.1 hl.1 (leafOk_edge_within hok)
    (limOk_of (leafOk_edge_low hok).1) hfo
  have hn16 : (blkOf a s (g 32).toNat).coords.length ≤ 16 := hw _ (blkOf_mem hBF.1)
  have e1413 : g' 1413 = g 1013 + BitVec.ofNat 64 (24 * i) := by
    rw [hv 1413 (.var 34) (by simp [w1105vs])]; exact h34
  obtain ⟨-, -, hW, h16⟩ := hSQ.1.2 s hs
  have hW' : (g 1013, 384) ∈ L := by rw [hL, hBF.2.2.2.1]; exact List.mem_cons_of_mem _ hW
  have h0B : ((c1109 s).envAt k g' st'.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show ((c1109 s).regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  have hnw := (hs'.2.2.1.2 _ hW').2.1.2.1
  unfold NoWrap at hnw
  simp only at hnw
  have hi16 : i < 16 := by omega
  refine ⟨fun r b m h7 hb => ?_, fun r hr => absurd hr List.not_mem_nil,
    fun r r2 b m b2 m2 h7 hne hx hb hb2 _ => ?_, ⟨fun q hq => by simp [c1109] at hq, fun q hq => ?_, ?_⟩⟩
  · obtain rfl : r = 7 := by have := hlen hb; omega
    rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inr ⟨List.not_mem_nil, _, hW', ?_, ?_⟩ <;> rw [e1413, toNat_add_ofNat _ _ (by omega)] <;> simp only <;> omega
  · rcases hx with hx | ⟨h72, -⟩
    · exact absurd hx List.not_mem_nil
    · have := hlen hb
      have := hlen hb2
      omega
  · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
  · have e32 : g' 32 = g 32 := hv 32 (.var 32) (by simp [w1105vs])
    refine ⟨BF.keep hBF e32 (hv 33 (.var 33) (by simp [w1105vs])) hkB (hk _ hkm.1) (hk _ hkm.2.2.2.1)
        (hk _ hkm.2.2.1), L0, i, cp, ts, ?_, hSQ.keep hk hlow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hkT 1175 (by simp), hkT 1174 (by simp)]; exact hL
    · rw [hkT 1174 (by simp)]; exact hcap
    · rw [hkT 1174 (by simp), e32]; exact hnc
    · rw [e32]; exact hn16
    · rw [e32]; exact hi
    · rw [hv 31 (.bin .add .W64 (.var 31) (.lit 1)) (by simp [w1105vs])]; exact h31
    · rw [e1413, hkB 1013 (by decide)]
    · rw [hkB 1004 (by decide), e32]; exact hcp
    · rw [hv 34 (.var 35) (by simp [w1105vs])]; exact h35
    · rw [hv 35 (.var 36) (by simp [w1105vs]), e32]; exact h36
    · rw [e32]; exact hT1
    · rw [e32]
      exact LimbsAt.of3 hT2 (hv 1260 (.var 1260) (by simp [w1105vs, termV]))
        (hv 1261 (.var 1261) (by simp [w1105vs, termV])) (hv 1262 (.var 1262) (by simp [w1105vs, termV]))
    · rw [hkT 1176 (by simp)]; exact hts
    · rw [hkT 1174 (by simp)]; exact hsz
    · rw [hkT 1175 (by simp)]
      have hx : (g 1175, 48 * (g 1174).toNat) ∈ L := by rw [hL]; exact List.mem_cons_self
      exact terms_keep hx (hs'.2.2.1.2 _ hx).2.1.2.1 hsz hkeep hT

omit [Host] in
/-- `R15 - 32` (`left32`) at `32 m` bytes left, `m ≥ 1`: `32 (m - 1)`. -/
theorem left32_toNat (x : BitVec 64) {m : Nat} (hx : x.toNat = 32 * m) (hm : 1 ≤ m) (h16 : m ≤ 16) :
    (BitVec.ofNat 64 18446744073709551584 + x).toNat = 32 * (m - 1) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hx]
  have e : 18446744073709551584 % 2 ^ 64 = 2 ^ 64 - 32 := rfl
  have hN : 1024 ≤ 2 ^ 64 := by decide
  rw [e]
  generalize 2 ^ 64 = N at hN ⊢
  rw [show N - 32 + 32 * m = N + (32 * (m - 1)) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- **The next coordinate** (1119 to 1105): `R15 - 32` nonzero, so `i + 1 < n`. -/
theorem e1119_1105 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1119 s)
      (BaseE rt S σ0 m0 a [] (c1119 s) (Q1119 a m0 s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1119 s) (.edge (c1105 s) 7 σo wo) lf = true)
    (hc1 : condIn (.not (.cmp .eq .W64 (.bin .and .W64 left32 left32) (.lit 0))) true lf = true)
    (hg : hasG (c1119 s) (c1105 s) [] w1119vs0 lf = true) (hfo : frameOnly lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1119 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1105 s) (BaseE rt S σ0 m0 a [] (c1105 s) (Q1105 a m0 s))
      (gOf (sigmaOf (c1119 s) (c1105 s) lf.S) ((c1119 s).envAt k g st.data)) st' := by
  set env := (c1119 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1119 s) (c1105 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1119vs0 → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (by
    simp only [w1119vs0, List.mem_append, keepSV_mem j hj, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1119vs0, keepBV, List.mem_append, this, true_or, or_true])
  have hkT : ∀ j ∈ [1174, 1175, 1176], g' j = g j := fun j hj => hv j (.var j) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl <;> simp [w1119vs0, termV])
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have hc := cond_of hl.2.1 hc1
  simp only [left32, SBool.eval, Sym.eval, cmp_eq, add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hc
  change BitVec.ofNat 64 18446744073709551584 + g 36 ≠ BitVec.ofNat 64 0 at hc
  refine edge_plain h hS hA rfl rfl rfl rfl rfl hok (List.all_eq_true.mpr fun _ _ => rfl) hl
    fun σ L hs' hreg hq => ?_
  rw [← hg']
  obtain ⟨hBF, L0, i, cp, ts, hL, hSQ, hcap, hnc, hn16, hi, h31, h34, hcp, h35, h36, hT1, hT2, hts, hsz, hT⟩ := hq
  have hkeep := blk_kept h hS hA (by simpa using hreg) hs'.2.2.1 hl.1 (leafOk_edge_within hok)
    (limOk_of (leafOk_edge_low hok).1) hfo
  have hi1 : i + 1 < (blkOf a s (g 32).toNat).coords.length := by
    have hne : (g 36).toNat ≠ 32 := fun h32 => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, h32, BitVec.toNat_ofNat]; rfl))
    clear hc
    rw [h36] at hne
    omega
  clear hc
  have e32 : g' 32 = g 32 := hv 32 (.var 32) (by simp [w1119vs0])
  refine ⟨BF.keep hBF e32 (hv 33 (.var 33) (by simp [w1119vs0])) hkB (hk _ hkm.1) (hk _ hkm.2.2.2.1)
      (hk _ hkm.2.2.1), L0, i + 1, cp, ts, ?_, hSQ.keep hk hlow, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
  · rw [hkT 1175 (by simp), hkT 1174 (by simp)]; exact hL
  · rw [hkT 1174 (by simp)]; exact hcap
  · rw [hkT 1174 (by simp), e32]; exact hnc
  · rw [e32]; omega
  · rw [e32]; unfold r9max; omega
  · rw [e32]; exact hi1
  · rw [hv 31 (.var 31) (by simp [w1119vs0])]
    show g 31 + 1#64 = _
    rw [h31, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  · rw [hv 34 (.bin .add .W64 (.lit 24) (.var 34)) (by simp [w1119vs0]), hkB 1013 (by decide)]
    simp only [Sym.eval, add_eq]
    show BitVec.ofNat 64 24 + g 34 = _
    rw [h34, BitVec.add_comm, add_lit_add, show 24 * i + 24 = 24 * (i + 1) by omega]
  · rw [hkB 1004 (by decide), e32]; exact hcp
  · rw [hv 35 (.bin .add .W64 (.lit 32) (.var 35)) (by simp [w1119vs0])]
    simp only [Sym.eval, add_eq]
    show BitVec.ofNat 64 32 + g 35 = _
    rw [h35, BitVec.add_comm, add_lit_add, show 32 * i + 32 = 32 * (i + 1) by omega]
  · rw [hv 36 left32 (by simp [w1119vs0]), e32]
    simp only [left32, Sym.eval, add_eq]
    show (BitVec.ofNat 64 18446744073709551584 + g 36).toNat = _
    rw [left32_toNat _ h36 (by omega) (by omega)]
    omega
  · rw [e32]; exact hT1
  · rw [e32]
    exact LimbsAt.of3 hT2 (hv 1260 (.var 1260) (by simp [w1119vs0, termV]))
      (hv 1261 (.var 1261) (by simp [w1119vs0, termV])) (hv 1262 (.var 1262) (by simp [w1119vs0, termV]))
  · rw [hkT 1176 (by simp)]; exact hts
  · rw [hkT 1174 (by simp)]; exact hsz
  · rw [hkT 1175 (by simp)]
    have hx : (g 1175, 48 * (g 1174).toNat) ∈ L := by rw [hL]; exact List.mem_cons_self
    exact terms_keep hx (hs'.2.2.1.2 _ hx).2.1.2.1 hsz hkeep hT

/-- **The block's last coordinate done** (1119 to 1138): the block's `LeafBlock`, its index (RBP, ghost 31) and the
weights' count (R12, 32). -/
theorem e1119_1138 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1119 s)
      (BaseE rt S σ0 m0 a [] (c1119 s) (Q1119 a m0 s)) g st)
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk (c1119 s) (.edge (c1138 s) 7 σo wo) lf = true)
    (hg : hasG (c1119 s) (c1138 s) [] (w1119vs1 s) lf = true) {st' : MachineState}
    (hl : lf.Holds ((c1119 s).envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1138 s) (BaseE rt S σ0 m0 a [8] (c1138 s) (Q1138 a s))
      (gOf (sigmaOf (c1119 s) (c1138 s) lf.S) ((c1119 s).envAt k g st.data)) st' := by
  set env := (c1119 s).envAt k g st.data
  set g' := gOf (sigmaOf (c1119 s) (c1138 s) lf.S) env with hg'
  have hv : ∀ j v, (j, v) ∈ w1119vs1 s → g' j = v.eval env := fun j v hj => gS hg env hj
  have hk : ∀ j ∈ keepS, g' j = g j := fun j hj => hv j (.var j) (by
    simp only [w1119vs1, List.mem_append, keepSV_mem j hj, or_true])
  have hkB : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1119vs1, keepBV, List.mem_append, this, true_or, or_true])
  have hlow : ∀ j < 31, g' j = g j := fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hkm := keepS_mem hs
  have e31 : g' 31 = g 32 := hv 31 (.var 32) (by simp [w1119vs1])
  have e32 : g' 32 = g 33 := hv 32 (.var 33) (by simp [w1119vs1])
  have e1411 : g' 1411 = g (1163 + 4 * s) + g 32 * BitVec.ofNat 64 8 := by
    rw [hv 1411 (.bin .add .W64 (.var (1163 + 4 * s)) (.bin .mul .W64 (.var 32) (.lit 8))) (by simp [w1119vs1])]
    simp only [Sym.eval, add_eq, mul_eq]
    rfl
  have e1412 : g' 1412 = g 1004 := hv 1412 (.var 1004) (by simp [w1119vs1])
  refine edge_blk h hS hA (List.append_nil _).symm rfl rfl rfl rfl rfl (le_refl 7) hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl hs fun σ L _ _ hq => ?_
  rw [← hg']
  obtain ⟨hBF, L0, i, cp, ts, hL, hSQ, -⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  have hb := hBF.1
  have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hBF
  refine ⟨(g 32).toNat, g (1163 + 4 * s), hb, by rw [hL]; exact List.mem_cons_of_mem _ (hSQ.1.1.2 s hs hne).1,
    by rw [e1411, mul8_ofNat], by rw [e1412, b2, hp],
    al1138 (by rw [e1411, hk _ hkm.2.2.2.2.1, e31]) (by rw [hkB 1004 (by decide), e1412]),
    by rw [hL]; exact (hSQ.app [_]).keep hk hlow, ?_⟩
  exact ⟨by rw [e31]; exact b1, by rw [hkB 1004 (by decide), hk _ hkm.1, e31]; exact b2,
    by rw [e32, hk _ hkm.2.2.2.1]; exact b3, by rw [hkB 1013 (by decide), hk _ hkm.2.2.1]; exact b4,
    by rw [hkB 1020 (by decide)]; exact b5, by rw [hkB 1029 (by decide), hk _ hkm.1]; exact b6⟩

omit [Host] in
theorem walk1119 : ∀ s < 3, ∃ l1 l2 l3, run code jumpTargets cutsC (c1119 s).i (c1119 s).S = some [l1, l2, l3] ∧
    walkB (c1119 s) [.edge (c1105 s) 7, .edge (c1138 s) 7, .stop] [l1, l2, l3] = true ∧
    leavesOk (w1119chk s) [l1, l2, l3] = true
  | 0, _ => by
    have h1 := w1119_0_ok; have h2 := w1119_chk0; rw [w1119_0] at h1 h2; exact ⟨_, _, _, w1119_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1119_1_ok; have h2 := w1119_chk1; rw [w1119_1] at h1 h2; exact ⟨_, _, _, w1119_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1119_2_ok; have h2 := w1119_chk2; rw [w1119_2] at h1 h2; exact ⟨_, _, _, w1119_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- **After `push_terms`**: the next coordinate, or the block's `LeafBlock`. Its `panic_bounds_check` (1559, the
block's index against layout `s`'s offsets' count) is refuted: the index is below the side's blocks' count. -/
theorem step_c1119 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1119 s)
      (BaseE rt S σ0 m0 a [] (c1119 s) (WQB a s (Q1119 a m0 s))) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1105 s)
        (BaseE rt S σ0 m0 a [] (c1105 s) (WQB a s (Q1105 a m0 s))) g' st') ∨
      ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1138 s)
        (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a s (Q1138 a s))) g' st') st := by
  obtain ⟨l1, l2, l3, hrun, hw, hc⟩ := walk1119 s hs
  simp only [walkB, leavesOk, w1119chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨⟨⟨c1, g1⟩, f1⟩, ⟨⟨⟨-, -⟩, g2⟩, f2⟩, c3⟩ := hc
  have hA0 := (At2.unwq (At2.unwqb hA).1).1
  have hQW : ∀ σ L g d, Q1119 a m0 s σ L g d → ∀ t < 3, (g (1239 + 8 * t), 384) ∈ L := fun _ _ _ _ hq t ht => by
    obtain ⟨-, L0, -, -, -, hL, hSQ, -⟩ := hq
    rw [hL]
    exact List.mem_cons_of_mem _ (hSQ.wts t ht)
  have hin : (g 32).toNat < (g (1164 + 4 * s)).toNat := by
    obtain ⟨-, -, σ, L, -, -, hq⟩ := hA0.p
    obtain ⟨hBF, L0, -, -, -, -, hSQ, -⟩ := hq
    have hne : sideBs a s ≠ [] := List.ne_nil_of_length_pos (show 0 < len a s by have := hBF.1; omega)
    rw [(hSQ.1.1.2 s hs hne).2]
    exact hBF.1
  exact At2.walk hp hA hrun ⟨ret_edge h1 _ _, ret_edge h2 _ _, ret_stop h3 _ _, trivial⟩
    ⟨fun st' hl => .done _ (.inl ⟨_, At2.wqbF h hS hA (fun hA0 => e1119_1105 h hS hs hA0 h1 c1 g1 f1 hl) hQW h1
       (List.all_eq_true.mpr fun _ _ => rfl) hl f1
       (wv_keep g1 fun j hj => by simp only [w1119vs0, List.mem_append, keepSV_mem _ (keepA_sub _ hj), or_true])
       (beta_keep g1 (by simp [w1119vs0, keepBV, keepB]) (by simp [w1119vs0, keepBV, keepB])
         (by simp [w1119vs0, keepBV, keepB]))⟩),
     fun st' hl => .done _ (.inr ⟨_, At2.wqbF h hS hA (fun hA0 => e1119_1138 h hS hs hA0 h2 g2 hl) hQW h2
       (List.all_eq_true.mpr fun _ _ => rfl) hl f2
       (wv_keep g2 fun j hj => by simp only [w1119vs1, List.mem_append, keepSV_mem _ (keepA_sub _ hj), or_true])
       (beta_keep g2 (by simp [w1119vs1, keepBV, keepB]) (by simp [w1119vs1, keepBV, keepB])
         (by simp [w1119vs1, keepBV, keepB]))⟩),
     fun st' hl => absurd (cond_of hl.2.1 c3) (by
       simp only [SBool.eval, Sym.eval, cmp_ult]
       intro hf
       rw [decide_eq_false_iff_not] at hf
       exact hf hin),
     trivial⟩

omit [Host] in
theorem walk1105 : ∀ s < 3, ∃ l1 l2, run code jumpTargets cutsC (c1105 s).i (c1105 s).S = some [l1, l2] ∧
    walkB (c1105 s) [.stop, .edge (c1109 s) 7] [l1, l2] = true ∧ leavesOk (w1105chk s) [l1, l2] = true
  | 0, _ => by
    have h1 := w1105_0_ok; have h2 := w1105_chk0; rw [w1105_0] at h1 h2; exact ⟨_, _, w1105_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1105_1_ok; have h2 := w1105_chk1; rw [w1105_1] at h1 h2; exact ⟨_, _, w1105_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1105_2_ok; have h2 := w1105_chk2; rw [w1105_2] at h1 h2; exact ⟨_, _, w1105_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- **The coordinates' loop's head**: `push_terms`' call. Its `panic_bounds_check` (1557, `w[i]` with `i` the
weights' count 16) is refuted: `i < n ≤ 16`. -/
theorem step_c1105 (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) (hw : ∀ b ∈ sideBs a s, b.coords.length ≤ 16) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1105 s)
      (BaseE rt S σ0 m0 a [] (c1105 s) (WQB a s (Q1105 a m0 s))) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (c1109 s)
        (BaseE rt S σ0 m0 a [] (c1109 s) (WQB a s (Q1109 a m0 s))) g' st') st := by
  obtain ⟨l1, l2, hrun, hw', hc⟩ := walk1105 s hs
  simp only [walkB, leavesOk, w1105chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw' hc
  obtain ⟨h1, h2⟩ := hw'
  obtain ⟨c1, ⟨c2, f2⟩, g2⟩ := hc
  obtain ⟨-, -, σ, L, -, -, hq⟩ := (At2.unwq (At2.unwqb hA).1).1.p
  obtain ⟨hBF, L0, i, cp, ts, -, hSQ, -, hn, -, -, hi, h31, -⟩ := hq
  have hn16 := hw _ (blkOf_mem hBF.1)
  obtain ⟨-, -, -, h16⟩ := hSQ.1.2 s hs
  clear hn
  have h33 : g 33 = BitVec.ofNat 64 16 := by rw [hBF.2.2.1]; exact h16
  exact At2.walk hp hA hrun ⟨ret_stop h1 _ _, ret_edge h2 _ _, trivial⟩
    ⟨fun st' hl => by
      have hc := cond_of hl.2.1 c1
      simp only [SBool.eval, Sym.eval, cmp_eq, add_eq, beq_iff_eq] at hc
      change g 33 = g 31 + BitVec.ofNat 64 1 at hc
      rw [h33, show BitVec.ofNat 64 1 = 1#64 from rfl, h31] at hc
      have hi16 : i < 16 := by omega
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi16 (by decide))] at this
      omega,
     fun st' hl => .done _ ⟨_, At2.wqbF h hS hA (fun hA0 => e1105_1109 h hS hs hw hA0 h2 f2 g2 hl)
       (fun _ _ _ _ hq t ht => by
         obtain ⟨-, L0, -, -, -, hL, hSQ, -⟩ := hq
         rw [hL]
         exact List.mem_cons_of_mem _ (hSQ.wts t ht))
       h2 (List.all_eq_true.mpr fun _ _ => rfl) hl f2
       (wv_keep g2 fun j hj => by simp only [w1105vs, List.mem_append, keepSV_mem _ (keepA_sub _ hj), or_true])
       (beta_keep g2 (by simp [w1105vs, keepBV, keepB]) (by simp [w1105vs, keepBV, keepB])
         (by simp [w1105vs, keepBV, keepB]))⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
