module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.Ends.Drop

/-!
# `segments::run`'s merge (x86-64): the outputs dropped when a segment failed

`headInDrop` proves `HeadInDrop` (`Merge.HeadIn`), given `drop_glue::<Out>`'s contract
(`OutDropSpec`): the scan (2147) stops at the first `None`, output `j0`; then

- 2156 to 2169: output `j0 + 1`'s address (R14) and the count of the outputs from it on (RBX, a
  division by `584` as a multiply-high);
- 2170 (`dropRest`): each output from `j0 + 1` on dropped if `Some`;
- 2176 to 2188: `j0` to the frame's word `16`; at `j0 = 0`, `Fail` (4355);
- 2189 (`dropFirst`): outputs `0` to `j0 - 1` dropped, all `Some`; to `Fail`.

`DropSite`: what the drops need of memory at `Ran`. `Dropped S m`: since `Ran`, the outputs whose
index is in `S` were dropped: one run (`Drops`) that wrote the callees' stack and the frame's words
`W` (here `inW`) and gave the runtime those outputs' blocks. The cut's facts at `Fail` follow once,
at the end (`Dropped.post`). A failed merge's drops (`Merge.FailDrop`) use the same statements, with
no word written and its own blocks `xb` freed first.

`ran_merge` is part (d) with both walks: from `Ran` to `MergeHead 0` or `Fail`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segmentCount segOut segMachine)

open ProverX64V3Clmul.Hints (GPowHdr GPowAt gpowBytes)

open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meetsB leaf_pc R_sub_add cT cZ)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt OutHdrs OutDropSpec OutPlace outsBlocks)

open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_post Frame.ext Frame.refl Frame.get_eq
  apart_of_pairwise)

open ProverX64V3Clmul.Trace (eval_load ofNat_toNat' shr_apply add_ofInt_zero)

open ProverAsm.Commit.X64 (InRange.exists inRange_off not_inRange_of_apart' Apart.symm)

@[expose] public section

/-! ## The walks' states and leaves -/

/-- The frame alone. -/
def frS : SState := init [2456] [(.rsp, .ptr 0 8)]

/-- At 2170: the frame and the output's first word (read-only), at R14. -/
def restS : SState := initRo [1] [2456, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)] [] []

/-- `⌈2 ^ 72 / 584⌉`. -/
def magic : Sym := .lit 8086243977516515777

/-- `x / 584`, as the code computes it. -/
def quotS (x : Sym) : Sym := .bin .shr .W64 (.bin .mulhi .W64 magic x) (.lit 8)

/-- The output past the first `None`. -/
def nextO : Sym := .bin .add .W64 (.reg .r15) (.lit 584)

/-- No output past it. -/
def cEnd : SBool := .cmp .eq .W64 (.load 0 112 8) nextO

/-- 2156's shapes: no output past the first `None`; the loop. -/
def pastSp : List LSpec :=
  [⟨[(cEnd, true)], .at 2176, [], [(.rsp, .ptr 0 8), (.r15, .reg .r15)]⟩,
    ⟨[(cEnd, false)], .at 2170, [], [(.rsp, .ptr 0 8), (.r15, .reg .r15), (.r14, nextO),
      (.rbx, quotS (.bin .sub .W64 (.load 0 112 8) nextO))]⟩]

/-- The outputs left, one fewer, in `r`. -/
def lessS (r : Reg64) : Sym := .bin .sub .W64 (.reg r) (.lit 1)

/-- That was the last. -/
def cLast (r : Reg64) : SBool := .cmp .eq .W64 (lessS r) (.lit 0)

/-- The return address's write. -/
def retMem : List Write := [⟨0, 0, 8, .retAddr⟩]

/-- 2170's shapes: past a `None`, the end or the next output; the drop's call. -/
def restSp : List LSpec :=
  [⟨[(cLast .rbx, true), (cNoneO, true)], .at 2176, [], [(.rsp, .ptr 0 8), (.r15, .reg .r15)]⟩,
    ⟨[(cLast .rbx, false), (cNoneO, true)], .at 2170, [], [(.rsp, .ptr 0 8), (.r15, .reg .r15),
      (.r14, .ptr 1 584), (.rbx, lessS .rbx)]⟩,
    ⟨[(cNoneO, false)], .call ExecuteRunVec2.entryLabel 2175, retMem, [(.rsp, .ptr 0 0),
      (.rdi, .ptr 1 0), (.r14, .ptr 1 0), (.r15, .reg .r15), (.rbx, .reg .rbx)]⟩]

/-- The next output's address, from `r`. -/
def nextS (r : Reg64) : Sym := .bin .add .W64 (.lit 584) (.reg r)

/-- 2175's shapes: the end; the next output. -/
def restRetSp : List LSpec :=
  [⟨[(cLast .rbx, true)], .at 2176, [], [(.rsp, .ptr 0 8), (.r15, .reg .r15)]⟩,
    ⟨[(cLast .rbx, false)], .at 2170, [], [(.rsp, .ptr 0 8), (.r15, .reg .r15), (.r14, nextS .r14),
      (.rbx, lessS .rbx)]⟩]

/-- The outputs before the first `None`. -/
def firstS : Sym := quotS (.bin .sub .W64 (.reg .r15) (.load 0 32 8))

/-- The first `None` is output `0`. -/
def cFirst : SBool := .cmp .eq .W64 (.reg .r15) (.load 0 32 8)

/-- 2176's shapes: no output at all; the first `None` output `0`; the second loop. -/
def midSp : List LSpec :=
  [⟨[(cZ (.load 0 80 8), true)], .at 2196, [⟨0, 24, 8, firstS⟩], []⟩,
    ⟨[(cFirst, true), (cZ (.load 0 80 8), false)], .at 4355, [⟨0, 24, 8, firstS⟩],
      [(.rsp, .ptr 0 8)]⟩,
    ⟨[(cFirst, false), (cZ (.load 0 80 8), false)], .at 2189, [⟨0, 24, 8, firstS⟩],
      [(.rsp, .ptr 0 8), (.rbx, .load 0 32 8), (.r14, firstS)]⟩]

/-- The second loop's call, returning to `i`. -/
def firstSp (i : Nat) : List LSpec :=
  [⟨[], .call ExecuteRunVec2.entryLabel i, retMem, [(.rsp, .ptr 0 0), (.rdi, .reg .rbx),
    (.rbx, .reg .rbx), (.r14, .reg .r14)]⟩]

/-- After it: the next output, at `i`; the end. -/
def firstRetSp (i : Nat) : List LSpec :=
  [⟨[((cLast .r14).not, true)], .at i, [],
      [(.rsp, .ptr 0 8), (.rbx, nextS .rbx), (.r14, lessS .r14)]⟩,
    ⟨[((cLast .r14).not, false)], .at 4355, [], [(.rsp, .ptr 0 8)]⟩]

end

section

set_option Elab.async false

sym_walk wPast := run code jumpTargets [2170, 2176] 2156 frS

sym_walk wRest := run code jumpTargets [2170, 2176] 2170 restS

sym_walk wRestRet := run code jumpTargets [2170, 2176] 2175 frS

sym_walk wMid := run code jumpTargets [2189, 2196, 4355] 2176 frS

sym_walk wFirst := run code jumpTargets [2189, 4355] 2189 frS

sym_walk wFirstRet := run code jumpTargets [2189, 4355] 2192 frS

theorem past_meets : ∃ lv, run code jumpTargets [2170, 2176] 2156 frS = some lv ∧
    meets lv pastSp = true := ⟨_, wPast, by decide⟩

theorem rest_meets : ∃ lv, run code jumpTargets [2170, 2176] 2170 restS = some lv ∧
    meets lv restSp = true := ⟨_, wRest, by decide +kernel⟩

theorem restRet_meets : ∃ lv, run code jumpTargets [2170, 2176] 2175 frS = some lv ∧
    meets lv restRetSp = true := ⟨_, wRestRet, by decide⟩

theorem mid_meets : ∃ lv, run code jumpTargets [2189, 2196, 4355] 2176 frS = some lv ∧
    meets lv midSp = true := ⟨_, wMid, by decide⟩

theorem first_meets : ∃ lv, run code jumpTargets [2189, 4355] 2189 frS = some lv ∧
    meets lv (firstSp 2192) = true := ⟨_, wFirst, by decide +kernel⟩

theorem firstRet_meets : ∃ lv, run code jumpTargets [2189, 4355] 2192 frS = some lv ∧
    meets lv (firstRetSp 2189) = true := ⟨_, wFirstRet, by decide⟩

end

@[expose] public section

/-! ## What the drops keep -/

/-- **The run since the memory `d`** (`Ran`'s, or a failed merge's), the runtime then at `σ`: it gave
back the blocks `bs`, wrote only the callees' stack and the frame's words `W`, and left the hole
alone. -/
structure Drops [Host] (c : Ctx) (W : List (Nat × Nat)) (σ : RtState) (d : DataMem) (bs : List Region) (σ' : RtState)
    (d' : DataMem) : Prop where
  fr : Frame c.rt σ σ' (fun p ↦ c.callStk p ∨ InWords c W p) (InRegions bs) (c.virt d) (c.virt d')
  live : LiveSwap σ σ' bs []
  hole : HoleKept (c.virt d) (c.virt d')

/-- **What the drops need of memory `d`**: `L` outputs at `ob`, in a block of the call's (`lv`);
output `i`'s blocks `obl i` are the call's, none the outputs' block, pairwise apart, none holding
the kit's data; the blocks `xb` the run frees before the drops (a failed merge's; none at `Ran`) are
the call's too, neither the outputs' block nor an output's, none holding the kit's data. -/
structure DropSite [Host] (c : Ctx) (L : Nat) (ob : BitVec 64) (obl : Nat → List Region)
    (xb lv : List Region) (σ : RtState) (tb : Option GPowHdr) (d : DataMem) : Prop where
  sofar : Sofar c σ lv tb d
  align : (rspOf c.m0).toNat % 16 = 8
  env : RunEnv c σ tb d
  block : (ob, outBytes * L) ∈ lv
  low : ob.toNat + outBytes * L < 2 ^ 64
  sub : ∀ i < L, ∀ b ∈ obl i, b ∈ lv
  fresh : ∀ i < L, ∀ b ∈ obl i, b ≠ (ob, outBytes * L)
  apart : Disjoint (outsBlocks obl L)
  kitOff : ∀ i < L, ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → ¬ InRegions (obl i) q
  xSub : ∀ b ∈ xb, b ∈ lv
  xOff : ∀ b ∈ xb, b ≠ (ob, outBytes * L) ∧ ∀ i < L, b ∉ obl i
  xKit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → ¬ InRegions xb q

/-- **The drops' site from the outputs held** (`OutsHeld`), the blocks `xb` freed first. -/
theorem DropSite.of_held [Host] {c : Ctx} {yp : WalkState GPow} {L : Nat} {ob : BitVec 64}
    {obl : Nat → List Region} {own xb lv : List Region} {σ : RtState} {tb : Option GPowHdr}
    {d : DataMem} (hs : Sofar c σ lv tb d) (hal : (rspOf c.m0).toNat % 16 = 8) (he : RunEnv c σ tb d) (hown : ∀ b ∈ own, b ∈ lv)
    (hob : (ob, outBytes * L) ∈ own) (hO : OutsHeld c yp own ob obl L d) (hx : ∀ b ∈ xb, b ∈ lv)
    (hxo : ∀ b ∈ xb, b ∉ own)
    (hxk : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → ¬ InRegions xb q) :
    DropSite c L ob obl xb lv σ tb d where
  sofar := hs
  align := hal
  env := he
  block := hown _ hob
  low := (hs.apart.2.2 _ (hs.live_of_lv (hown _ hob))).2.2.2.2.2
  sub := fun i hi b hb ↦ hown b (hO.sub i hi hb)
  fresh := hO.fresh
  apart := hO.apart
  kitOff := hO.kitOff
  xSub := hx
  xOff := fun b hb ↦ ⟨fun e ↦ hxo b hb (e ▸ hob), fun i hi hbi ↦ hxo b hb (hO.sub i hi hbi)⟩
  xKit := hxk

/-- **Output `i` is `Some`** in memory `d`: it holds an out `g`, whose heap owns `obl i`. -/
def SomeAt [Host] (c : Ctx) (ob : BitVec 64) (obl : Nat → List Region) (d : DataMem) (i : Nat) :
    Prop :=
  ∃ g : SegOut, (∃ x, OutAt d (slot ob i) x g) ∧
    c.KS.Heap d (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g.1 g.2.1 g.2.2 (obl i)

/-- **Output `i` is `None`** and owns no block, **or `Some`**, its first word a capacity. -/
def OptAt [Host] (c : Ctx) (ob : BitVec 64) (obl : Nat → List Region) (d : DataMem) (i : Nat) :
    Prop :=
  (WordAt d (slot ob i) 8 (2 ^ 64 - 1) ∧ obl i = []) ∨
    ∃ v, SomeAt c ob obl d i ∧ WordAt d (slot ob i) 8 v ∧ v < 2 ^ 63

/-- **The blocks `xb` freed and the outputs of the indices `S` dropped**, at the machine `m`: RSP
`R`, the direction flag clear, the run since `d` (`Drops`), and the frame's words the drops' code
reads. -/
structure Dropped [Host] (c : Ctx) (W : List (Nat × Nat)) (L : Nat) (ob : BitVec 64)
    (obl : Nat → List Region) (xb : List Region) (σ : RtState) (d : DataMem) (S : Nat → Prop)
    (m : MachineData) : Prop where
  rsp : rspOf m = c.R
  df : m.df = false
  run : ∃ bs σ', (∀ b, b ∈ bs ↔ b ∈ xb ∨ ∃ i < L, S i ∧ b ∈ obl i) ∧ Drops c W σ d bs σ' m.dmem
  base : WordAt m.dmem (c.R + 24#64) 8 ob.toNat
  stop : WordAt m.dmem (c.R + 104#64) 8 (slot ob L).toNat
  cap : WordAt m.dmem (c.R + 192#64) 8 L

/-- The frame's environment at `m`, the calls returning to `r`. -/
def frEnv [Host] (c : Ctx) (m : MachineData) (r : Nat) : Env :=
  Env.ofMachine m [(c.R - 8#64, 2456)] (fun _ ↦ 0) (Host.addrOf (c.k + r)).toBitVec

/-- With the 8 bytes at `a`, read-only. -/
def outEnv [Host] (c : Ctx) (m : MachineData) (a : BitVec 64) (r : Nat) : Env :=
  { Env.ofMachine m [(c.R - 8#64, 2456), (a, 8)] (fun _ ↦ 0) (Host.addrOf (c.k + r)).toBitVec with
    roRegions := [1] }

end

public section

/-! ## Addresses and counts -/

/-- The first output's address. -/
theorem slot_zero (ob : BitVec 64) : slot ob 0 = ob := by
  unfold slot
  rw [Nat.mul_zero]
  exact BitVec.add_zero _

/-- Two outputs' addresses, or an output's and the end, are equal only at one index. -/
theorem slot_inj {ob : BitVec 64} {L i j : Nat} (h : ob.toNat + outBytes * L < 2 ^ 64) (hi : i ≤ L)
    (hj : j ≤ L) (e : slot ob i = slot ob j) : i = j := by
  have e1 := congrArg BitVec.toNat e
  rw [slot_nat h hi, slot_nat h hj] at e1
  unfold outBytes at e1
  omega

/-- The bytes from output `i` to output `i + m`, as the code subtracts them. -/
theorem slot_sub_apply (ob : BitVec 64) (i m : Nat) :
    BinOp.apply .sub .W64 (slot ob (i + m)) (slot ob i) = BitVec.ofNat 64 (outBytes * m) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [slot_add, BitVec.add_comm]
  exact BitVec.add_sub_cancel _ _

/-- One fewer. -/
theorem less_apply (m : Nat) : BinOp.apply .sub .W64 (BitVec.ofNat 64 (m + 1)) (BitVec.ofNat 64 1) =
    BitVec.ofNat 64 m := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- The high half of a product. -/
theorem mulhi_apply (x y : BitVec 64) :
    BinOp.apply .mulhi .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  simp [BinOp.apply, low, ext]
  simp only [BitVec.unsigned, Int.shiftRight_eq_div_pow]; norm_cast

/-- **`584 m / 584`, as the code computes it**: `mulhi(⌈2 ^ 72 / 584⌉, 584 m) >> 8`. -/
theorem quot_apply {m : Nat} (hm : outBytes * m < 2 ^ 64) :
    BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 8086243977516515777)
      (BitVec.ofNat 64 (outBytes * m))) (BitVec.ofNat 64 8) = BitVec.ofNat 64 m := by
  have hm' : 584 * m < 2 ^ 64 := hm
  have h1 : 8086243977516515777 * (584 * m) / 2 ^ 64 = 256 * m := by
    rw [show 8086243977516515777 * (584 * m) = 72 * m + 2 ^ 64 * (256 * m) by omega,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (show 72 * m < 2 ^ 64 by omega),
      Nat.zero_add]
  rw [mulhi_apply, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8086243977516515777 < 2 ^ 64 by decide), Nat.mod_eq_of_lt hm,
    show outBytes * m = 584 * m from rfl, h1,
    shr_apply (show 256 * m < 2 ^ 64 by omega) 8 (by decide),
    show 256 * m / 2 ^ 8 = m by omega]

/-! ## The site -/

variable [Host] {c : Ctx} {L : Nat} {ob : BitVec 64} {obl : Nat → List Region} {xb lv bs : List Region}
  {W : List (Nat × Nat)}
  {σ σ' : RtState} {tb : Option GPowHdr} {d d' : DataMem} {S : Nat → Prop}

/-- Two outputs' blocks are apart. -/
theorem DropSite.two (hX : DropSite c L ob obl xb lv σ tb d) {i j : Nat} (hi : i < L) (hj : j < L)
    (hne : i ≠ j) : ∀ a ∈ obl i, ∀ b ∈ obl j, Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨-, hp⟩ := List.pairwise_flatMap.mp hX.apart.2
  have hlt : ∀ k k', k < k' → k' < L → ∀ a ∈ obl k, ∀ b ∈ obl k', Apart a.1 a.2 b.1 b.2 := by
    intro k k' h1 h2
    have := List.pairwise_iff_getElem.mp hp k k' (by simp; omega) (by simp; omega) h1
    simpa only [List.getElem_range] using this
  intro a ha b hb
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hlt i j h hj a ha b hb
  · exact Apart.symm (hlt j i h hi b hb a ha)

/-- An output's blocks are pairwise apart. -/
theorem DropSite.one (hX : DropSite c L ob obl xb lv σ tb d) {i : Nat} (hi : i < L) :
    Disjoint (obl i) :=
  ⟨fun b hb ↦ hX.apart.1 b (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hb⟩),
    (List.pairwise_flatMap.mp hX.apart.2).1 i (List.mem_range.mpr hi)⟩

/-- A block of an output's is live. -/
theorem DropSite.live (hX : DropSite c L ob obl xb lv σ tb d) {i : Nat} (hi : i < L) {b : Region}
    (hb : b ∈ obl i) : b ∈ σ.live :=
  hX.sofar.live_of_lv (hX.sub i hi b hb)

/-- The blocks given back are the call's. -/
theorem DropSite.bs_lv (hX : DropSite c L ob obl xb lv σ tb d)
    (hbs : ∀ b, b ∈ bs ↔ b ∈ xb ∨ ∃ i < L, S i ∧ b ∈ obl i) : ∀ b ∈ bs, b ∈ lv := fun b hb ↦ by
  rcases (hbs b).mp hb with h | ⟨i, hi, -, hbi⟩
  · exact hX.xSub b h
  · exact hX.sub i hi b hbi

/-- **A block of an output not dropped is none given back**, nor shares a byte with one. -/
theorem DropSite.not_bs (hX : DropSite c L ob obl xb lv σ tb d)
    (hbs : ∀ b, b ∈ bs ↔ b ∈ xb ∨ ∃ i < L, S i ∧ b ∈ obl i) {i : Nat} (hi : i < L) (hS : ¬ S i)
    {q : BitVec 64} (hq : InRegions (obl i) q) : ¬ InRegions bs q := by
  obtain ⟨a, ha, hin⟩ := hq
  rintro ⟨b, hb, hin'⟩
  have hla := hX.sofar.apart
  rcases (hbs b).mp hb with h | ⟨j, hj, hSj, hbj⟩
  · have hbl := hX.sofar.live_of_lv (hX.xSub b h)
    exact not_inRange_of_apart' (apart_of_pairwise hla.2.1 (hX.live hi ha) hbl
      fun e ↦ (hX.xOff b h).2 i hi (e ▸ ha)) (hla.2.2 a (hX.live hi ha)).2.1 (hla.2.2 b hbl).2.1
      hin hin'
  exact not_inRange_of_apart' (hX.two hi hj (fun e ↦ hS (e ▸ hSj)) a ha b hbj)
    (hla.2.2 a (hX.live hi ha)).2.1 (hla.2.2 b (hX.live hj hbj)).2.1 hin hin'

/-- **The outputs' block shares no byte with the blocks given back.** -/
theorem DropSite.block_off (hX : DropSite c L ob obl xb lv σ tb d)
    (hbs : ∀ b, b ∈ bs ↔ b ∈ xb ∨ ∃ i < L, S i ∧ b ∈ obl i) {q : BitVec 64}
    (hq : InRange ob (outBytes * L) q) : ¬ InRegions bs q := by
  rintro ⟨b, hb, hin⟩
  have hla := hX.sofar.apart
  have ho := hX.sofar.live_of_lv hX.block
  rcases (hbs b).mp hb with h | ⟨j, hj, -, hbj⟩
  · have hbl := hX.sofar.live_of_lv (hX.xSub b h)
    exact not_inRange_of_apart' (apart_of_pairwise hla.2.1 ho hbl fun e ↦ (hX.xOff b h).1 e.symm)
      (hla.2.2 _ ho).2.1 (hla.2.2 b hbl).2.1 hq hin
  exact not_inRange_of_apart' (apart_of_pairwise hla.2.1 ho (hX.live hj hbj)
    fun e ↦ hX.fresh j hj b hbj e.symm) (hla.2.2 _ ho).2.1 (hla.2.2 b (hX.live hj hbj)).2.1 hq hin

/-- The stack holds no byte of the blocks given back. -/
theorem DropSite.stk_off (hX : DropSite c L ob obl xb lv σ tb d) (hb : ∀ b ∈ bs, b ∈ lv)
    {q : BitVec 64} (hq : scratchRet c.m0 (c.S + segRunFrame) q) : ¬ InRegions bs q := by
  rintro ⟨b, hbs, hin⟩
  have hl := hX.sofar.live_of_lv (hb b hbs)
  exact not_inRange_of_apart' (hX.sofar.stackLive b hl) (hX.sofar.apart.2.2 b hl).2.1
    hX.sofar.stack_noWrap hin hq

/-! ## The run -/

/-- What the run writes itself is on the call's stack. -/
theorem drop_scratch (hX : DropSite c L ob obl xb lv σ tb d) (hW : Below W) {q : BitVec 64}
    (hq : c.callStk q ∨ InWords c W q) : scratch c.m0 (c.S + segRunFrame) q :=
  hq.elim c.call_scratch (inWords_scratch hX.sofar hW)

/-- The runtime's precondition for the call's whole stack, along the run. -/
theorem Drops.rtPre (hX : DropSite c L ob obl xb lv σ tb d) (hb : ∀ b ∈ bs, b ∈ lv)
    (D : Drops c W σ d bs σ' d') : RtPre c.rt (c.S + segRunFrame) σ' (c.virt d') :=
  ProverX64V3Clmul.KeccakGkr.RtPre.of_frame hX.sofar.rtPre D.fr rfl (Nat.le_refl _)
    fun _ hp hs ↦ hX.stk_off hb hs hp

/-- **A safe byte in no block given back** keeps its value. -/
theorem Drops.get_eq (hX : DropSite c L ob obl xb lv σ tb d) (hW : Below W) (D : Drops c W σ d bs σ' d')
    {p : BitVec 64} (hp : Safe c σ d p) (hn : ¬ InRegions bs p) : d'.get? p = d.get? p :=
  Frame.get_eq D.fr hp.1.1 (fun h ↦ hp.2 (scratchRet_of_scratch (drop_scratch hX hW h))) hn hp.1.2

/-- **The run's own writes**, to the callees' stack and the frame's words `W`. -/
theorem Drops.write (hX : DropSite c L ob obl xb lv σ tb d) (hWb : Below W) (hb : ∀ b ∈ bs, b ∈ lv)
    (D : Drops c W σ d bs σ' d') {d2 : DataMem} (hk : Kept d' d2) {X : BitVec 64 → Prop}
    (hs : SameOutside d' d2 X) (hx : ∀ p, X p → c.callStk p ∨ InWords c W p) :
    Drops c W σ d bs σ' d2 := by
  have hP := D.rtPre hX hb
  have hin : ∀ p, X p → scratchRet c.m0 (c.S + segRunFrame) p := fun p hp ↦
    scratchRet_of_scratch (drop_scratch hX hWb (hx p hp))
  have hF : Frame c.rt σ σ' (fun p ↦ (c.callStk p ∨ InWords c W p) ∨ X p) (InRegions bs)
      (c.virt d) (c.virt d2) :=
    Frame.ext (m := c.virt d') D.fr hk hs (fun p hp ↦ hP.2.2.2.1 p (hin p hp))
      fun l hl i hi h ↦ hP.2.2.2.2.2 l hl i hi (hin _ h)
  exact ⟨hF.mono (fun p hp ↦ hp.elim id (hx p)) fun _ h ↦ h, D.live,
    D.hole.trans (HoleKept.of_sameOutside (m := c.virt d') (m' := c.virt d2) hs fun p hp ↦
      D.fr.kept_at (hX.sofar.stack_mapped (hin p hp)) (hX.sofar.rtPre.2.2.2.1 p (hin p hp))
        (hX.stk_off hb (hin p hp)))⟩

/-- **A run that writes nothing.** -/
theorem Drops.start (hX : DropSite c L ob obl xb lv σ tb d) : Drops c W σ d [] σ d :=
  ⟨Frame.refl hX.sofar.rtPre, fun x ↦ by simp, HoleKept.refl _⟩

/-- **The call's frame above `R` is kept** by the calls. -/
theorem Drops.frame_eq (hX : DropSite c L ob obl xb lv σ tb d) (hW : Below W) (hb : ∀ b ∈ bs, b ∈ lv)
    (D : Drops c W σ d bs σ' d') {o k : Nat} (hon : o + k ≤ 2448) (hav : OffW W o k) :
    SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 o) k := fun i hi ↦ by
  have h := hX.sofar
  have hin : InRange c.R 2448 (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    inRange_off _ (by omega)
  have hst := h.frame_stack (h.frame_hi hin)
  refine Frame.get_eq D.fr (h.rtPre.2.2.2.1 _ hst) ?_ (hX.stk_off hb hst) (h.stack_mapped hst)
  rintro (hc | hw)
  · exact h.not_callStk hin hc
  · exact frameW_off h hW hon hav hi hw

/-! ## A drop -/

/-- The dropped set, up to its indices' blocks. -/
theorem Dropped.congr {m m' : MachineData} {S' : Nat → Prop} (h : Dropped c W L ob obl xb σ d S m)
    (hS : ∀ b, (∃ i < L, S i ∧ b ∈ obl i) ↔ ∃ i < L, S' i ∧ b ∈ obl i) (hd : m'.dmem = m.dmem)
    (hr : rspOf m' = c.R) (hdf : m'.df = false) : Dropped c W L ob obl xb σ d S' m' := by
  obtain ⟨-, -, ⟨bs, σ', hbs, D⟩, h1, h2, h3⟩ := h
  refine ⟨hr, hdf, ⟨bs, σ', fun b ↦ (hbs b).trans (or_congr_right (hS b)), ?_⟩, ?_, ?_, ?_⟩ <;> rw [hd]
  · exact D
  · exact h1
  · exact h2
  · exact h3

/-- **The outputs' block's bytes are as at `Ran`.** -/
theorem Dropped.word {m : MachineData} (hX : DropSite c L ob obl xb lv σ tb d) (hW : Below W)
    (h : Dropped c W L ob obl xb σ d S m) {i : Nat} (hi : i < L) {v : Nat}
    (hw : WordAt d (slot ob i) 8 v) : WordAt m.dmem (slot ob i) 8 v := by
  obtain ⟨bs, σ', hbs, D⟩ := h.run
  refine WordAt.of_agree hw fun j hj ↦ ?_
  have hin : InRange ob (outBytes * L) (slot ob i + BitVec.ofNat 64 j) :=
    slot_in hi (by unfold outBytes; omega)
  exact D.get_eq hX hW (hX.sofar.live_safe (hX.sofar.live_of_lv hX.block) hin) (hX.block_off hbs hin)

/-- **`drop_glue::<Out>` of output `i`**, `Some` and not yet dropped, from its call: RSP `R - 8`, RDI
the output, only the return address written. It returns past the call to RSP `R`, the callee-saved
registers as at the call, output `i` dropped too, the frame's words kept; or the machine stops. -/
theorem Dropped.dropW (hX : DropSite c L ob obl xb lv σ tb d) (hW : Below W)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) {m : MachineData}
    (h : Dropped c W L ob obl xb σ d S m) {i r : Nat} (hi : i < L) (hS : ¬ S i)
    (hsome : SomeAt c ob obl d i) {st1 : MachineState}
    (hpc : st1.pc = Kraken.label! ExecuteRunVec2.entryLabel)
    (hret : retOf st1.data = Host.addrOf (c.k + r)) (hrsp1 : rspOf st1.data = c.R - 8#64)
    (hdf : st1.data.df = false) (hrdi : reg st1.data .rdi = slot ob i)
    (hk : Kept m.dmem st1.data.dmem)
    (hso : SameOutside m.dmem st1.data.dmem (InRange (c.R - 8#64) 8)) :
    Eventually (step1 Host.exe) (fun st2 ↦ AllocAbort st2 ∨ (st2.pc = Host.addrOf (c.k + r) ∧
      (∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q) ∧
      Dropped c W L ob obl xb σ d (fun t ↦ S t ∨ t = i) st2.data ∧
      ∀ o v, o + 8 ≤ 2448 → WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v →
        WordAt st2.data.dmem (c.R + BitVec.ofNat 64 o) 8 v)) st1 := by
  have hs := hX.sofar
  have hla := hs.apart
  obtain ⟨bs, σ', hbs, D⟩ := h.run
  have hb := hX.bs_lv hbs
  -- the leaf's write: the call's return address
  have D1 : Drops c W σ d bs σ' st1.data.dmem :=
    D.write hX hW hb hk hso fun p hp ↦ .inl (hs.ret_callStk hp)
  have hP1 := D1.rtPre hX hb
  -- the call's precondition
  have hpre : RtPre c.rt (c.S + WalkMem.walkFrame) σ' st1.data := by
    have hP : RtPre c.rt (c.S + WalkMem.walkFrame + 2448) σ' (c.virt st1.data.dmem) := by
      rw [show c.S + WalkMem.walkFrame + 2448 = c.S + segRunFrame by rw [segRunFrame_eq]; omega]
      exact hP1
    exact ProverX64V3Clmul.Runtime.RtPre.of_push hP (by rw [hrsp1, c.R_sub8]; rfl)
      (Kept.refl _) (SameOutside.refl _ _)
  obtain ⟨g, ⟨x, hO⟩, hH⟩ := hsome
  have hag : ∀ p, InRange ob (outBytes * L) p ∨ InRegions (obl i) p ∨ InRegions c.KS.ro p ∨
      c.KS.reads p → st1.data.dmem.get? p = d.get? p := by
    rintro p (hp | hp | hp | hp)
    · exact D1.get_eq hX hW (hs.live_safe (hs.live_of_lv hX.block) hp) (hX.block_off hbs hp)
    · obtain ⟨b, hbi, hin⟩ := hp
      exact D1.get_eq hX hW (hs.live_safe (hX.live hi hbi) hin) (hX.not_bs hbs hi hS ⟨b, hbi, hin⟩)
    all_goals
      refine D1.get_eq hX hW (hX.env.kit_safe (by tauto)) ?_
      rintro ⟨b, hbb, hin⟩
      rcases (hbs b).mp hbb with h | ⟨j, hj, -, hbj⟩
      · exact hX.xKit p (by tauto) ⟨b, h, hin⟩
      · exact hX.kitOff j hj p (by tauto) ⟨b, hbj, hin⟩
  have hliv : BlocksLive σ' st1.data.dmem (obl i) := fun b hbi ↦ by
    have hm := hla.2.2 b (hX.live hi hbi)
    refine ⟨(mem_of_swap D1.live b).mpr ⟨hX.live hi hbi, fun hbb ↦ ?_⟩,
      fun j hj ↦ D1.fr.kept_at (hm.1 j hj) (hla.1 b (hX.live hi hbi) j hj)
        (hX.not_bs hbs hi hS ⟨b, hbi, ProverAsm.Commit.X64.inRange_add _ hj⟩), hm.2.1⟩
    have h0 : InRange b.1 b.2 b.1 := by
      show (b.1 - b.1).toNat < b.2
      rw [BitVec.sub_self]
      exact hm.2.2.2.2.1
    exact hX.not_bs hbs hi hS ⟨b, hbi, h0⟩ ⟨b, hbb, h0⟩
  have hpl : OutPlace σ' st1.data (c.S + WalkMem.walkFrame) (obl i) := by
    have hobl := hs.live_of_lv hX.block
    have hstk : ∀ p, scratchRet st1.data (c.S + WalkMem.walkFrame) p →
        scratchRet c.m0 (c.S + segRunFrame) p := fun p hp ↦
      scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp1 hp))
    have hob : ∀ p, InRange (slot ob i) outBytes p → InRange ob (outBytes * L) p := fun p hp ↦ by
      obtain ⟨j, hj, rfl⟩ := inRange_addr hp
      exact slot_in hi hj
    unfold OutPlace
    rw [hrdi]
    refine ⟨fun j hj ↦ D1.fr.kept_at (hs.live_safe hobl (slot_in hi hj)).1.2
        (hs.live_safe hobl (slot_in hi hj)).1.1 (hX.block_off hbs (slot_in hi hj)), ?_, fun l hl j hj h ↦
      (hs.wOk _ (.inr ⟨(ob, outBytes * L), List.mem_append_right _ hX.block, hob _ h⟩)).2.2.2.1
        l hl j hj rfl, fun p hp ↦ ⟨fun ho ↦ ?_, fun h ↦ (hs.live_safe hobl (hob p hp)).2 (hstk p h),
      fun ⟨b, hbi, hin⟩ ↦ not_inRange_of_apart' (apart_of_pairwise hla.2.1 hobl (hX.live hi hbi)
        fun e ↦ hX.fresh i hi b hbi e.symm) (hla.2.2 _ hobl).2.1 (hla.2.2 b (hX.live hi hbi)).2.1
        (hob p hp) hin⟩, fun p ⟨b, hbi, hin⟩ h ↦ (hs.live_safe (hX.live hi hbi) hin).2 (hstk p h)⟩
    · have h1 := slot_nat hX.low hi.le
      have h2 : outBytes * (i + 1) ≤ outBytes * L := Nat.mul_le_mul_left _ hi
      have h3 := hX.low
      unfold NoWrap
      rw [h1]
      rw [Nat.mul_succ] at h2
      omega
    · have hS := (hs.live_safe hobl (hob p hp)).1
      rcases D1.fr.2.2.2.2.1 p ho with h | h | h
      · exact hS.1 h
      · have hm : (d.get? p).isSome := hS.2
        have hn : (d.get? p).isNone := h
        rw [Option.isNone_iff_eq_none.mp hn] at hm
        cases hm
      · exact hX.block_off hbs (hob p hp) h
  have hc := hdrop σ' g (obl i) st1.data (by
    refine ⟨hpre, .of_push (by have := hX.align; have := hs.toNats; omega) hrsp1 hdf, ?_, ?_, hliv, hX.one hi, hpl⟩ <;> rw [hrdi]
    · exact ⟨x, outAt_keep hi hH hO hag⟩
    · exact heap_keep hi hH hag)
  have est : (⟨st1.data, Kraken.label! ExecuteRunVec2.entryLabel⟩ : MachineState) = st1 :=
    congrArg (fun q ↦ (⟨st1.data, q⟩ : MachineState)) hpc.symm
  rw [est] at hc
  refine hc.mono fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, σ'', hpost, hsw, hdf2, hh⟩ | h2
  swap
  · exact .inl h2
  have hS1 : ∀ p, scratch st1.data (c.S + WalkMem.walkFrame) p → c.callStk p :=
    fun _ hp ↦ c.callStk_of_scratch hrsp1 hp
  have F2 : Frame c.rt σ' σ'' (scratch st1.data (c.S + WalkMem.walkFrame)) (InRegions (obl i))
      (c.virt st1.data.dmem) (c.virt st2.data.dmem) := by
    have hF := Frame.of_postRel hpost fun _ h ↦ h
    unfold ProverX64V3Clmul.KeccakGkr.Frame at hF ⊢
    exact hF
  have D2 : Drops c W σ d (bs ++ obl i) σ'' st2.data.dmem := by
    refine ⟨(D1.fr.trans F2).mono (fun p hp ↦ hp.elim id fun h ↦ .inl (hS1 p h)) ?_, fun y ↦ ?_,
      fun p hp hn ↦ hh p hp (D1.hole p hp hn)⟩
    · rintro p (⟨b, h1, h2⟩ | ⟨b, h1, h2⟩)
      · exact ⟨b, List.mem_append_left _ h1, h2⟩
      · exact ⟨b, List.mem_append_right _ h1, h2⟩
    · rw [hsw y, D1.live y]
      simp only [List.mem_append, List.not_mem_nil, or_false, not_or]
      tauto
  -- a frame word stays: the leaf writes below it, and the callee
  have hw : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt m.dmem (c.R + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ by
    refine WordAt.of_agree hw fun j hj ↦ ?_
    have hin : InRange c.R 2448 (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
      inRange_off _ (by omega)
    have hst := hs.frame_stack (hs.frame_hi hin)
    refine (Frame.get_eq F2 (hP1.2.2.2.1 _ hst) (fun h ↦ hs.not_callStk hin (hS1 _ h))
      (hX.stk_off (hX.sub i hi) hst) (D1.fr.kept_at (hs.stack_mapped hst) (hs.rtPre.2.2.2.1 _ hst)
        (hX.stk_off hb hst))).trans (hso _ fun h ↦ ?_)
    exact hs.not_callStk hin (hs.ret_callStk h)
  refine .inr ⟨hpc2.trans hret, hpost.1.1, ⟨by rw [hrsp2, hrsp1]; exact BitVec.sub_add_cancel _ _,
    hdf2, ⟨bs ++ obl i, σ'', fun b ↦ ?_, D2⟩, hw (o := 24) (by decide) h.base,
    hw (o := 104) (by decide) h.stop, hw (o := 192) (by decide) h.cap⟩, fun _ _ ho hw' ↦ hw ho hw'⟩
  rw [List.mem_append, hbs b]
  constructor
  · rintro ((h | ⟨j, hj, hSj, hbj⟩) | hbi)
    · exact .inl h
    · exact .inr ⟨j, hj, .inl hSj, hbj⟩
    · exact .inr ⟨i, hi, .inr rfl, hbi⟩
  · rintro (h | ⟨j, hj, hSj | rfl, hbj⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨j, hj, hSj, hbj⟩)
    · exact .inr hbj

/-- **`Dropped.dropW`** without the frame's other words. -/
theorem Dropped.drop (hX : DropSite c L ob obl xb lv σ tb d) (hW : Below W)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) {m : MachineData}
    (h : Dropped c W L ob obl xb σ d S m) {i r : Nat} (hi : i < L) (hS : ¬ S i)
    (hsome : SomeAt c ob obl d i) {st1 : MachineState}
    (hpc : st1.pc = Kraken.label! ExecuteRunVec2.entryLabel)
    (hret : retOf st1.data = Host.addrOf (c.k + r)) (hrsp1 : rspOf st1.data = c.R - 8#64)
    (hdf : st1.data.df = false) (hrdi : reg st1.data .rdi = slot ob i)
    (hk : Kept m.dmem st1.data.dmem)
    (hso : SameOutside m.dmem st1.data.dmem (InRange (c.R - 8#64) 8)) :
    Eventually (step1 Host.exe) (fun st2 ↦ AllocAbort st2 ∨ (st2.pc = Host.addrOf (c.k + r) ∧
      (∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q) ∧
      Dropped c W L ob obl xb σ d (fun t ↦ S t ∨ t = i) st2.data)) st1 :=
  (h.dropW hX hW hdrop hi hS hsome hpc hret hrsp1 hdf hrdi hk hso).mono fun _ h ↦
    h.imp_right fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

/-! ## The environments -/

/-- The frame is data memory along the run. -/
theorem Dropped.frame_mapped (hX : DropSite c L ob obl xb lv σ tb d) {m : MachineData}
    (h : Dropped c W L ob obl xb σ d S m) :
    Mapped m.dmem (c.R - 8#64) 2456 ∧ NoWrap (c.R - 8#64) 2456 := by
  obtain ⟨bs, σ', hbs, D⟩ := h.run
  have hst := fun (i : Nat) (hi : i < 2456) ↦ hX.sofar.frame_stack (ProverAsm.Commit.X64.inRange_add (c.R - 8#64) hi)
  obtain ⟨-, hR8, -, h1, h2⟩ := hX.sofar.toNats
  have hn := segRunFrame_eq
  refine ⟨fun i hi ↦ D.fr.kept_at (hX.sofar.stack_mapped (hst i hi)) (hX.sofar.rtPre.2.2.2.1 _ (hst i hi))
    (hX.stk_off (hX.bs_lv hbs) (hst i hi)), ?_⟩
  unfold NoWrap at h2 ⊢
  rw [hR8]
  omega

theorem frEnv_wf {m : MachineData} (h : Mapped m.dmem (c.R - 8#64) 2456 ∧ NoWrap (c.R - 8#64) 2456)
    {r : Nat} : (frEnv c m r).WFRo :=
  (Env.wf_of (env := frEnv c m r) ⟨h, trivial⟩ (List.pairwise_singleton _ _)).toWFRo

theorem frEnv_base (m : MachineData) (r : Nat) : (frEnv c m r).base 0 = c.R - 8#64 :=
  Env.base_eq rfl

theorem frEnv_match {m : MachineData} (h : rspOf m = c.R) {r : Nat} : Match (frEnv c m r) frS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg m .rsp = c.R - 8#64 + BitVec.ofInt 64 8
    exact h.trans (R_sub_add c.R).symm, trivial⟩ trivial trivial trivial

/-- RSP at a leaf at `R`. -/
theorem frEnv_rsp (m : MachineData) (r : Nat) : (Sym.ptr 0 8).eval (frEnv c m r) = c.R := by
  show (frEnv c m r).base 0 + BitVec.ofInt 64 8 = c.R
  rw [frEnv_base, R_sub_add]

theorem outEnv_base0 (m : MachineData) (a : BitVec 64) (r : Nat) :
    (outEnv c m a r).base 0 = c.R - 8#64 := Env.base_eq rfl

theorem outEnv_wf (hX : DropSite c L ob obl xb lv σ tb d) {m : MachineData}
    (h : Dropped c W L ob obl xb σ d S m) {i : Nat} (hi : i < L) {u : Nat}
    (hu : WordAt m.dmem (slot ob i) 8 u) {r : Nat} : (outEnv c m (slot ob i) r).WFRo := by
  obtain ⟨hm, hnw⟩ := h.frame_mapped hX
  have hs := hX.sofar
  have hn : (slot ob i).toNat = ob.toNat + outBytes * i := slot_nat hX.low hi.le
  have hle : outBytes * (i + 1) ≤ outBytes * L := Nat.mul_le_mul_left _ hi
  have hlow := hX.low
  have hnw1 : NoWrap (slot ob i) 8 := by
    unfold NoWrap
    unfold outBytes at *
    omega
  have hap : Apart (c.R - 8#64) 2456 (slot ob i) 8 := by
    refine Ends.apart_of_forall hnw hnw1 (by decide) (by decide) fun j hj hin ↦ ?_
    obtain ⟨t, ht, e⟩ := InRange.exists hin
    have hb : InRange ob (outBytes * L) (c.R - 8#64 + BitVec.ofNat 64 j) := by
      rw [e]
      exact slot_in hi (by unfold outBytes; omega)
    exact (hs.live_safe (hs.live_of_lv hX.block) hb).2
      (hs.frame_stack (ProverAsm.Commit.X64.inRange_add _ hj))
  exact (Env.wf_of (env := outEnv c m (slot ob i) r) ⟨⟨hm, hnw⟩, ⟨hu.1, hnw1⟩, trivial⟩
    (List.pairwise_pair.mpr hap)).toWFRo

theorem outEnv_match {m : MachineData} (h : rspOf m = c.R) {a : BitVec 64} (h14 : reg m .r14 = a)
    {r : Nat} : Match (outEnv c m a r) restS m :=
  match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by
      show reg m .rsp = c.R - 8#64 + BitVec.ofInt 64 8
      exact h.trans (R_sub_add c.R).symm, by
      show reg m .r14 = a + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      exact h14, trivial⟩ trivial trivial trivial

/-- **A leaf that calls**: RSP `R - 8`, its only write the return address there. -/
theorem call_leaf {env : Env} {m : MachineData} (hwf : env.WFRo)
    (hb0 : env.regions[0]? = some (c.R - 8#64, 2456)) (hm0 : env.mem0 = m.dmem)
    (hnw : NoWrap (c.R - 8#64) 2456) {lf : Leaf} {sp : LSpec} (his : LeafIs lf sp)
    {m' : MachineData} (hM : Match env lf.S m') (hmem : sp.mem = retMem)
    (hrsp : (.rsp, .ptr 0 0) ∈ sp.regs) :
    rspOf m' = c.R - 8#64 ∧ Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (InRange (c.R - 8#64) 8) := by
  refine ⟨?_, by rw [← hm0]; exact hM.kept_ro hwf, fun q hq ↦ ?_⟩
  · refine (his.reg hM hrsp).trans ?_
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, add_ofInt_zero]
  · rw [← hm0]
    refine hM.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
    rw [his.2.2.1, hmem, retMem, List.mem_singleton] at hw
    subst hw
    change env.regions[0]? = some (b, sz) at hb
    rw [hb0] at hb
    cases hb
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    change (c.R - 8#64).toNat + 0 ≤ q.toNat at h1
    change q.toNat < (c.R - 8#64).toNat + 0 + 8 at h2
    omega

/-- The test of the last output. -/
theorem last_eval {env : Env} {r : Reg64} {n : Nat}
    (hr : (Sym.reg r).eval env = BitVec.ofNat 64 (n + 1)) (hn : n < 2 ^ 64) :
    (cLast r).eval env = decide (n = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 ((Sym.reg r).eval env) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [hr, less_apply, ProverX64V3Clmul.Trace.eq_apply hn (by decide)]

/-! ## The first loop: the outputs past the first `None` -/

/-- An index of `L` outputs is below `2 ^ 64`. -/
theorem DropSite.lt64 (hX : DropSite c L ob obl xb lv σ tb d) : L < 2 ^ 64 := by
  have := hX.low
  unfold outBytes at this
  omega

/-- **From 2170**: outputs `i` to `L - 1`, those between `j0` and `i` dropped, to 2176. -/
theorem dropRest (hp : PlacedBut 3626 code c.k) (hX : DropSite c L ob obl xb lv σ tb d)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) {j0 : Nat}
    (houts : ∀ i < L, OptAt c ob obl d i) :
    ∀ (n i : Nat) (st : MachineState), i + (n + 1) = L → j0 < i → st.pc = Host.addrOf (c.k + 2170) →
      reg st.data .r14 = slot ob i → reg st.data .rbx = BitVec.ofNat 64 (n + 1) →
      reg st.data .r15 = slot ob j0 →
      Dropped c inW L ob obl xb σ d (fun t ↦ j0 < t ∧ t < i) st.data →
      Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ (st'.pc = Host.addrOf (c.k + 2176) ∧
        reg st'.data .r15 = slot ob j0 ∧ Dropped c inW L ob obl xb σ d (fun t ↦ j0 < t) st'.data)) st := by
  have hL64 := hX.lt64
  have hW : Below inW := by decide
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro i st hin hj0 hpc h14 hbx h15 hD
    have hi : i < L := by omega
    -- the set after output `i`
    have hnext : ∀ b, (∃ t < L, ((j0 < t ∧ t < i) ∨ t = i) ∧ b ∈ obl t) ↔
        ∃ t < L, (j0 < t ∧ t < i + 1) ∧ b ∈ obl t := fun b ↦ by
      constructor
      · rintro ⟨t, ht, h | h, hb⟩
        · exact ⟨t, ht, ⟨h.1, by omega⟩, hb⟩
        · exact ⟨t, ht, ⟨by omega, by omega⟩, hb⟩
      · rintro ⟨t, ht, ⟨h1, h2⟩, hb⟩
        rcases Nat.lt_or_ge t i with h | h
        · exact ⟨t, ht, .inl ⟨h1, h⟩, hb⟩
        · exact ⟨t, ht, .inr (by omega), hb⟩
    obtain ⟨u, hu0, hcase⟩ : ∃ u, WordAt d (slot ob i) 8 u ∧
        ((u = 2 ^ 64 - 1 ∧ obl i = []) ∨ u < 2 ^ 63) := by
      rcases houts i hi with ⟨h1, h2⟩ | ⟨v, -, h1, h2⟩
      · exact ⟨_, h1, .inl ⟨rfl, h2⟩⟩
      · exact ⟨v, h1, .inr h2⟩
    have hu := hD.word hX hW hi hu0
    have hu64 : u < 2 ^ 64 := wordAt8_lt hu
    set env := outEnv c st.data (slot ob i) 2175 with henv
    have hwf : env.WFRo := outEnv_wf hX hD hi hu
    have hb0 : env.regions[0]? = some (c.R - 8#64, 2456) := rfl
    have hb1 : env.regions[1]? = some (slot ob i, 8) := rfl
    obtain ⟨-, hnwF⟩ := hD.frame_mapped hX
    have ev0 : cNoneO.eval env = decide (u = 2 ^ 64 - 1) := by
      show CmpOp.apply .eq .W64 (env.load 1 0 8) (BitVec.ofNat 64 18446744073709551615) = _
      rw [show env.load 1 0 8 = BitVec.ofNat 64 u from eval_load (by
        rw [Env.base_eq hb1, ProverX64V3Clmul.Trace.add_ofNat_zero]
        exact hu), ProverX64V3Clmul.Trace.eq_apply hu64 (by decide)]
      rfl
    have ev1 := last_eval (env := env) (r := .rbx) hbx (by omega)
    have hreg : ∀ r, (Sym.reg r).eval env = reg st.data r := fun _ ↦ rfl
    refine walk_meetsB hp rest_meets hwf (r := 2175) rfl (by decide) hpc
      (outEnv_match hD.rsp h14) fun sp hsp lf st1 his hl ↦ ?_
    obtain ⟨hM, hc, hpc1⟩ := hl
    have hc' := his.conds hc
    -- a leaf past a `None`
    have hnone : sp.mem = [] → (.rsp, .ptr 0 8) ∈ sp.regs →
        cNoneO.eval env = true → Dropped c inW L ob obl xb σ d (fun t ↦ j0 < t ∧ t < i + 1) st1.data :=
      fun hmem hrsp he ↦ by
        rw [ev0, decide_eq_true_iff] at he
        have hnil : obl i = [] := by
          rcases hcase with h | h
          · exact h.2
          · omega
        refine hD.congr (fun b ↦ ?_) (hM.dmem_eq_ro hwf (his.2.2.1.trans hmem))
          ((his.reg hM hrsp).trans ?_) (hM.df.trans hD.df)
        · rw [← hnext b]
          constructor
          · rintro ⟨t, ht, h, hb⟩
            exact ⟨t, ht, .inl h, hb⟩
          · rintro ⟨t, ht, h | rfl, hb⟩
            · exact ⟨t, ht, h, hb⟩
            · rw [hnil] at hb
              exact absurd hb List.not_mem_nil
        · show env.base 0 + BitVec.ofInt 64 8 = c.R
          rw [henv, outEnv_base0, R_sub_add]
    -- the call
    have hcall : lf.stop = .call ExecuteRunVec2.entryLabel 2175 → sp.mem = retMem →
        (.rsp, .ptr 0 0) ∈ sp.regs → (.rdi, .ptr 1 0) ∈ sp.regs → cNoneO.eval env = false →
        Eventually (step1 Host.exe) (fun st2 ↦ AllocAbort st2 ∨ (st2.pc = Host.addrOf (c.k + 2175) ∧
          (∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q) ∧
          Dropped c inW L ob obl xb σ d (fun t ↦ (j0 < t ∧ t < i) ∨ t = i) st2.data)) st1 := by
      intro hst hmem hrsp hrdi he
      rw [hst] at hpc1
      obtain ⟨hr1, hk1, hs1⟩ := call_leaf (m := st.data) hwf hb0 rfl hnwF his hM hmem hrsp
      refine hD.drop hX hW hdrop hi (fun h ↦ Nat.lt_irrefl _ h.2) ?_ hpc1.1 hpc1.2 hr1
        (hM.df.trans hD.df) ?_ hk1 hs1
      · rcases houts i hi with ⟨hw, -⟩ | ⟨v, hs, -⟩
        · rw [ev0, decide_eq_false_iff_not] at he
          exact absurd (hu0.2.symm.trans hw.2) he
        · exact hs
      · refine (his.reg hM hrdi).trans ?_
        show env.base 1 + BitVec.ofInt 64 0 = _
        rw [Env.base_eq hb1, add_ofInt_zero]
    simp only [restSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  · -- the last output
    have hiL : i + 1 = L := by omega
    have hall : ∀ b, (∃ t < L, (j0 < t ∧ t < i + 1) ∧ b ∈ obl t) ↔ ∃ t < L, j0 < t ∧ b ∈ obl t :=
      fun b ↦ ⟨fun ⟨t, ht, h, hb⟩ ↦ ⟨t, ht, h.1, hb⟩, fun ⟨t, ht, h, hb⟩ ↦
        ⟨t, ht, ⟨h, by omega⟩, hb⟩⟩
    rcases hsp with rfl | rfl | rfl
    · have hD1 := hnone rfl (by simp) hc'.2.1
      exact .done _ (.inr ⟨leaf_pc his rfl hpc1,
        ((his.reg hM (r := .r15) (v := .reg .r15) (by simp)).trans (hreg _)).trans h15,
        hD1.congr hall rfl hD1.rsp hD1.df⟩)
    · have := hc'.1.symm.trans ev1
      simp at this
    · refine (hcall his.2.1 rfl (by simp) (by simp) hc'.1).bind fun st2 h2 ↦ ?_
      rcases h2 with h2 | ⟨hpc2, hsv, hD2⟩
      · exact .done _ (.inl h2)
      have hF2 := hD2.frame_mapped hX
      have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 (0 + 1) :=
        (hsv .rbx rfl).trans (((his.reg hM (r := .rbx) (v := .reg .rbx) (by simp)).trans
          (hreg _)).trans hbx)
      have h152 : reg st2.data .r15 = slot ob j0 :=
        (hsv .r15 rfl).trans (((his.reg hM (r := .r15) (v := .reg .r15) (by simp)).trans
          (hreg _)).trans h15)
      have ev2 := last_eval (env := frEnv c st2.data 0) (r := .rbx) hbx2 (by decide)
      refine walk_meetsB hp restRet_meets (frEnv_wf hF2) (r := 0) rfl (by decide) hpc2
        (frEnv_match hD2.rsp) fun sp hsp lf st3 his3 hl3 ↦ .done _ (.inr ?_)
      obtain ⟨hM3, hc3, hpc3⟩ := hl3
      have hc3' := his3.conds hc3
      simp only [restRetSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl
      · exact ⟨leaf_pc his3 rfl hpc3,
          (his3.reg hM3 (r := .r15) (v := .reg .r15) (by simp)).trans h152,
          hD2.congr (fun b ↦ (hnext b).trans (hall b)) (hM3.dmem_eq_ro (frEnv_wf hF2) his3.2.2.1)
            ((his3.reg hM3 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _))
            (hM3.df.trans hD2.df)⟩
      · have := hc3'.1.symm.trans ev2
        simp at this
  · -- more outputs follow
    rcases hsp with rfl | rfl | rfl
    · have := hc'.1.symm.trans ev1
      simp at this
    · have hD1 := hnone rfl (by simp) hc'.2.1
      refine ih (i + 1) st1 (by omega) (by omega) (leaf_pc his rfl hpc1) ?_ ?_
        (((his.reg hM (r := .r15) (v := .reg .r15) (by simp)).trans (hreg _)).trans h15) hD1
      · exact ((his.reg hM (r := .r14) (v := .ptr 1 584) (by simp)).trans (eval_ptr hb1 584)).trans
          (slot_succ ob i)
      · refine (his.reg hM (r := .rbx) (v := lessS .rbx) (by simp)).trans ?_
        show BinOp.apply .sub .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
        rw [hbx, less_apply]
    · refine (hcall his.2.1 rfl (by simp) (by simp) hc'.1).bind fun st2 h2 ↦ ?_
      rcases h2 with h2 | ⟨hpc2, hsv, hD2⟩
      · exact .done _ (.inl h2)
      have hF2 := hD2.frame_mapped hX
      have hbx2 : reg st2.data .rbx = BitVec.ofNat 64 (n + 1 + 1) :=
        (hsv .rbx rfl).trans (((his.reg hM (r := .rbx) (v := .reg .rbx) (by simp)).trans
          (hreg _)).trans hbx)
      have h142 : reg st2.data .r14 = slot ob i := by
        refine (hsv .r14 rfl).trans ((his.reg hM (r := .r14) (v := .ptr 1 0) (by simp)).trans ?_)
        show env.base 1 + BitVec.ofInt 64 0 = _
        rw [Env.base_eq hb1, add_ofInt_zero]
      have h152 : reg st2.data .r15 = slot ob j0 :=
        (hsv .r15 rfl).trans (((his.reg hM (r := .r15) (v := .reg .r15) (by simp)).trans
          (hreg _)).trans h15)
      have ev2 := last_eval (env := frEnv c st2.data 0) (r := .rbx) hbx2 (by omega)
      refine walk_meetsB hp restRet_meets (frEnv_wf hF2) (r := 0) rfl (by decide) hpc2
        (frEnv_match hD2.rsp) fun sp hsp lf st3 his3 hl3 ↦ ?_
      obtain ⟨hM3, hc3, hpc3⟩ := hl3
      have hc3' := his3.conds hc3
      simp only [restRetSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
      rcases hsp with rfl | rfl
      · have := hc3'.1.symm.trans ev2
        simp at this
      · refine ih (i + 1) st3 (by omega) (by omega) (leaf_pc his3 rfl hpc3) ?_ ?_
          ((his3.reg hM3 (r := .r15) (v := .reg .r15) (by simp)).trans h152)
          (hD2.congr hnext (hM3.dmem_eq_ro (frEnv_wf hF2) his3.2.2.1)
            ((his3.reg hM3 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _))
            (hM3.df.trans hD2.df))
        · refine (his3.reg hM3 (r := .r14) (v := nextS .r14) (by simp)).trans ?_
          show BinOp.apply .add .W64 (BitVec.ofNat 64 584) (reg st2.data .r14) = _
          rw [h142, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, slot_succ]
        · refine (his3.reg hM3 (r := .rbx) (v := lessS .rbx) (by simp)).trans ?_
          show BinOp.apply .sub .W64 (reg st2.data .rbx) (BitVec.ofNat 64 1) = _
          rw [hbx2, less_apply]

/-! ## The second loop: the outputs before the first `None` -/

/-- **The loop at directive `h`**, whose call returns to `r` (2189 and 2192, or a failed merge's
4348 and 4352): outputs `i` to `j0 - 1`, all `Some`, those below `i` and past `j0` dropped, to
4355. -/
theorem dropFirst (hp : PlacedBut 3626 code c.k) (hX : DropSite c L ob obl xb lv σ tb d)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) (hW : Below W) {h r : Nat}
    {T T' : List Nat} [F : FenceAt 3626 code jumpTargets T] [F' : FenceAt 3626 code jumpTargets T'] (hB : h ∉ F.B) (hB' : r ∉ F'.B) (hw : ∃ lv, run code jumpTargets T h frS = some lv ∧
      meets lv (firstSp r) = true)
    (hwR : ∃ lv, run code jumpTargets T' r frS = some lv ∧ meets lv (firstRetSp h) = true)
    {j0 : Nat} (hj0 : j0 ≤ L) (hsome : ∀ j < j0, SomeAt c ob obl d j) :
    ∀ (n i : Nat) (st : MachineState), i + (n + 1) = j0 → st.pc = Host.addrOf (c.k + h) →
      reg st.data .rbx = slot ob i → reg st.data .r14 = BitVec.ofNat 64 (n + 1) →
      Dropped c W L ob obl xb σ d (fun t ↦ j0 < t ∨ t < i) st.data →
      Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ (st'.pc = Host.addrOf (c.k + 4355) ∧
        Dropped c W L ob obl xb σ d (fun t ↦ j0 < t ∨ t < j0) st'.data)) st := by
  have hL64 := hX.lt64
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro i st hin hpc hbx h14 hD
    have hi : i < L := by omega
    have hnext : ∀ b, (∃ t < L, ((j0 < t ∨ t < i) ∨ t = i) ∧ b ∈ obl t) ↔
        ∃ t < L, (j0 < t ∨ t < i + 1) ∧ b ∈ obl t := fun b ↦ by
      constructor
      · rintro ⟨t, ht, h1, hb⟩
        exact ⟨t, ht, by omega, hb⟩
      · rintro ⟨t, ht, h1, hb⟩
        exact ⟨t, ht, by omega, hb⟩
    have hF := hD.frame_mapped hX
    set env := frEnv c st.data r
    have hwf : env.WFRo := frEnv_wf hF
    refine walk_meetsB (hi := hB) hp hw hwf (r := r) rfl (by simp [Ends.callsTo, firstSp]) hpc (frEnv_match hD.rsp)
      fun sp hsp lf st1 his hl ↦ ?_
    obtain ⟨hM, -, hpc1⟩ := hl
    simp only [firstSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
    subst hsp
    obtain ⟨hr1, hk1, hs1⟩ := call_leaf (m := st.data) hwf rfl rfl hF.2 his hM rfl (by simp)
    rw [his.2.1] at hpc1
    refine (hD.drop hX hW hdrop hi (by show ¬ (j0 < i ∨ i < i); omega)
      (hsome i (by omega)) hpc1.1 hpc1.2 hr1
      (hM.df.trans hD.df) ((his.reg hM (r := .rdi) (v := .reg .rbx) (by simp)).trans hbx) hk1
      hs1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨hpc2, hsv, hD2⟩
    · exact .done _ (.inl h2)
    have hF2 := hD2.frame_mapped hX
    have hbx2 : reg st2.data .rbx = slot ob i :=
      (hsv .rbx rfl).trans ((his.reg hM (r := .rbx) (v := .reg .rbx) (by simp)).trans hbx)
    have h142 := (hsv .r14 rfl).trans
      ((his.reg hM (r := .r14) (v := .reg .r14) (by simp)).trans h14)
    have ev2 := last_eval (env := frEnv c st2.data 0) (r := .r14) h142 (by omega)
    refine walk_meetsB (hi := hB') hp hwR (frEnv_wf hF2) (r := 0) rfl rfl hpc2
      (frEnv_match hD2.rsp) fun sp hsp lf st3 his3 hl3 ↦ ?_
    obtain ⟨hM3, hc3, hpc3⟩ := hl3
    have hc3' := his3.conds hc3
    simp only [firstRetSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  · -- the last one
    have hij : i + 1 = j0 := by omega
    rcases hsp with rfl | rfl
    · have h : (!(cLast .r14).eval (frEnv c st2.data 0)) = true := hc3'.1
      rw [ev2] at h
      simp at h
    · refine .done _ (.inr ⟨leaf_pc his3 rfl hpc3, hD2.congr (fun b ↦ ?_)
        (hM3.dmem_eq_ro (frEnv_wf hF2) his3.2.2.1)
        ((his3.reg hM3 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _))
        (hM3.df.trans hD2.df)⟩)
      rw [hnext b, hij]
  · -- more follow
    rcases hsp with rfl | rfl
    · refine ih (i + 1) st3 (by omega) (leaf_pc his3 rfl hpc3) ?_ ?_
        (hD2.congr hnext (hM3.dmem_eq_ro (frEnv_wf hF2) his3.2.2.1)
          ((his3.reg hM3 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (frEnv_rsp _ _))
          (hM3.df.trans hD2.df))
      · refine (his3.reg hM3 (r := .rbx) (v := nextS .rbx) (by simp)).trans ?_
        show BinOp.apply .add .W64 (BitVec.ofNat 64 584) (reg st2.data .rbx) = _
        rw [hbx2, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm, slot_succ]
      · refine (his3.reg hM3 (r := .r14) (v := lessS .r14) (by simp)).trans ?_
        show BinOp.apply .sub .W64 (st2.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
        rw [h142, less_apply]
    · have h : (!(cLast .r14).eval (frEnv c st2.data 0)) = false := hc3'.1
      rw [ev2] at h
      simp at h

/-! ## Between the loops -/

/-- **From 2156**, output `j0` the first `None`, no output dropped: to 2176, those past it
dropped. -/
theorem dropPast (hp : PlacedBut 3626 code c.k) (hX : DropSite c L ob obl xb lv σ tb d)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) {j0 : Nat} (hj0 : j0 < L)
    (houts : ∀ i < L, OptAt c ob obl d i) {st : MachineState} (hpc : st.pc = Host.addrOf (c.k + 2156)) (h15 : reg st.data .r15 = slot ob j0)
    (hD : Dropped c inW L ob obl xb σ d (fun _ ↦ False) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ (st'.pc = Host.addrOf (c.k + 2176) ∧
      reg st'.data .r15 = slot ob j0 ∧ Dropped c inW L ob obl xb σ d (fun t ↦ j0 < t) st'.data)) st := by
  have hF := hD.frame_mapped hX
  set env := frEnv c st.data 0
  have hwf : env.WFRo := frEnv_wf hF
  have e104 : (Sym.load 0 112 8).eval env = slot ob L :=
    (frame_load (frEnv_base st.data 0) (o := 104) hD.stop).trans (ofNat_toNat' _)
  have enx : nextO.eval env = slot ob (j0 + 1) := by
    show BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 584) = _
    rw [h15, ProverX64V3Clmul.Trace.add_apply, slot_succ]
  have evE : cEnd.eval env = decide (slot ob L = slot ob (j0 + 1)) := by
    show CmpOp.apply .eq .W64 ((Sym.load 0 112 8).eval env) (nextO.eval env) = _
    rw [e104, enx, eq64_apply]
  refine walk_meetsB hp past_meets hwf (r := 0) rfl (by decide) hpc (frEnv_match hD.rsp)
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hM, hc, hpc1⟩ := hl
  have hc' := (his.conds hc)
  have hkeep : sp.mem = [] → (.rsp, .ptr 0 8) ∈ sp.regs → ∀ {S' : Nat → Prop},
      (∀ t < L, ¬ S' t) → Dropped c inW L ob obl xb σ d S' st1.data := fun hmem hrsp S' hS' ↦
    hD.congr (fun b ↦ ⟨fun ⟨_, _, h, _⟩ ↦ (h : False).elim, fun ⟨t, ht, h, _⟩ ↦ (hS' t ht h).elim⟩)
      (hM.dmem_eq_ro hwf (his.2.2.1.trans hmem)) ((his.reg hM hrsp).trans (frEnv_rsp _ _))
      (hM.df.trans hD.df)
  simp only [pastSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · have h := evE.symm.trans hc'.1
    rw [decide_eq_true_iff] at h
    have e := slot_inj hX.low (Nat.le_refl _) (Nat.succ_le_of_lt hj0) h
    exact .done _ (.inr ⟨leaf_pc his rfl hpc1,
      (his.reg hM (r := .r15) (v := .reg .r15) (by simp)).trans h15,
      hkeep rfl (by simp) fun t ht (h : j0 < t) ↦ by omega⟩)
  · have h := evE.symm.trans hc'.1
    rw [decide_eq_false_iff_not] at h
    obtain ⟨n, hn⟩ : ∃ n, j0 + 1 + (n + 1) = L := by
      have : j0 + 1 ≠ L := fun e ↦ h (by rw [e])
      exact ⟨L - j0 - 2, by omega⟩
    refine dropRest hp hX hdrop houts n (j0 + 1) st1 hn (Nat.lt_succ_self _) (leaf_pc his rfl hpc1)
      ((his.reg hM (r := .r14) (v := nextO) (by simp)).trans enx) ?_
      ((his.reg hM (r := .r15) (v := .reg .r15) (by simp)).trans h15)
      (hkeep rfl (by simp) fun t ht (h : j0 < t ∧ t < j0 + 1) ↦ by omega)
    refine (his.reg hM (r := .rbx) (v := quotS (.bin .sub .W64 (.load 0 112 8) nextO))
      (by simp)).trans ?_
    show BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 8086243977516515777)
      (BinOp.apply .sub .W64 ((Sym.load 0 112 8).eval env) (nextO.eval env))) (BitVec.ofNat 64 8) = _
    rw [e104, enx, ← hn, slot_sub_apply]
    refine quot_apply (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hX.low))
    omega

/-- **From 2176**, the outputs past the first `None`, `j0`, dropped: to 4355, the others too. -/
theorem dropMid (hp : PlacedBut 3626 code c.k) (hX : DropSite c L ob obl xb lv σ tb d)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) {j0 : Nat} (hj0 : j0 < L)
    (hnum : WordAt d (c.R + 72#64) 8 L) (hsome : ∀ j < j0, SomeAt c ob obl d j) {st : MachineState}
    (hpc : st.pc = Host.addrOf (c.k + 2176)) (h15 : reg st.data .r15 = slot ob j0)
    (hD : Dropped c inW L ob obl xb σ d (fun t ↦ j0 < t) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ (st'.pc = Host.addrOf (c.k + 4355) ∧
      Dropped c inW L ob obl xb σ d (fun t ↦ j0 < t ∨ t < j0) st'.data)) st := by
  have hL64 := hX.lt64
  have hF := hD.frame_mapped hX
  set env := frEnv c st.data 0
  have hwf : env.WFRo := frEnv_wf hF
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2456) := rfl
  have e24 : (Sym.load 0 32 8).eval env = slot ob 0 :=
    ((frame_load (frEnv_base st.data 0) (o := 24) hD.base).trans (ofNat_toNat' _)).trans
      (slot_zero ob).symm
  have e72 : (Sym.load 0 80 8).eval env = BitVec.ofNat 64 L :=
    have ⟨_, _, hbs, D⟩ := hD.run
    frame_load (frEnv_base st.data 0) (o := 72) (WordAt.of_agree hnum
      (D.frame_eq hX (by decide) (hX.bs_lv hbs) (o := 72) (k := 8) (by decide) (by decide)))
  have evZ : (cZ (.load 0 80 8)).eval env = false := by
    rw [Ends.cZ_eval, e72]
    exact decide_eq_false fun h ↦ by have := (Ends.ofNat_eq_zero hL64).mp h; omega
  have evF : cFirst.eval env = decide (slot ob j0 = slot ob 0) := by
    show CmpOp.apply .eq .W64 (reg st.data .r15) ((Sym.load 0 32 8).eval env) = _
    rw [h15, e24, eq64_apply]
  have eQ : firstS.eval env = BitVec.ofNat 64 j0 := by
    show BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 8086243977516515777)
      (BinOp.apply .sub .W64 (reg st.data .r15) ((Sym.load 0 32 8).eval env))) (BitVec.ofNat 64 8) = _
    have e0 := slot_sub_apply ob 0 j0
    rw [Nat.zero_add] at e0
    rw [h15, e24, e0]
    exact quot_apply (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hj0.le)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hX.low))
  refine walk_meetsB hp mid_meets hwf (r := 0) rfl (by decide) hpc (frEnv_match hD.rsp)
    fun sp hsp lf st1 his hl ↦ ?_
  obtain ⟨hM, hc, hpc1⟩ := hl
  have hc' := (his.conds hc)
  have hwB : ∀ w ∈ [((16 : Nat), (8 : Nat))], 0 < w.2 ∧ w.1 + w.2 ≤ 2448 := by decide
  -- the leaf's write: the frame's word `16`
  have hkeep : sp.mem = [⟨0, 24, 8, firstS⟩] → (.rsp, .ptr 0 8) ∈ sp.regs →
      Dropped c inW L ob obl xb σ d (fun t ↦ j0 < t) st1.data := fun hmem hrsp ↦ by
    have hs1 : SameOutside st.data.dmem st1.data.dmem (InWords c [(16, 8)]) :=
      within_words hM hwf hb0 hF.2 hwB (by unfold writesWithin; rw [his.2.2.1, hmem]; decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hM.kept_ro hwf
    obtain ⟨bs, σ', hbs, D⟩ := hD.run
    have kw : ∀ {o v : Nat}, o + 8 ≤ 2448 → OffW [(16, 8)] o 8 →
        WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v →
        WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := fun ho hav hw ↦
      WordAt.of_agree hw fun _ hj ↦ hs1 _ (frameW_off hX.sofar (by decide) ho hav hj)
    refine ⟨(his.reg hM hrsp).trans (frEnv_rsp _ _), hM.df.trans hD.df, ⟨bs, σ', hbs,
      D.write hX (by decide) (hX.bs_lv hbs) hk1 hs1 fun p ⟨w, hw, hin⟩ ↦ .inr ⟨w, ?_, hin⟩⟩,
      kw (o := 24) (by decide) (by decide) hD.base, kw (o := 104) (by decide) (by decide) hD.stop,
      kw (o := 192) (by decide) (by decide) hD.cap⟩
    rw [List.mem_singleton] at hw
    subst hw
    decide
  simp only [midSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl
  · have := hc'.1.symm.trans evZ
    cases this
  · have h := evF.symm.trans hc'.1
    rw [decide_eq_true_iff] at h
    have e := slot_inj hX.low hj0.le (Nat.zero_le _) h
    have hD1 := hkeep rfl (by simp)
    exact .done _ (.inr ⟨leaf_pc his rfl hpc1, hD1.congr (fun b ↦
      ⟨fun ⟨t, ht, h, hb⟩ ↦ ⟨t, ht, .inl h, hb⟩, fun ⟨t, ht, h, hb⟩ ↦
        ⟨t, ht, Or.resolve_right h fun h' ↦ Nat.not_lt_zero t (e ▸ h'), hb⟩⟩) rfl hD1.rsp hD1.df⟩)
  · have h := evF.symm.trans hc'.1
    rw [decide_eq_false_iff_not] at h
    obtain ⟨n, rfl⟩ : ∃ n, j0 = 0 + (n + 1) := by
      have : j0 ≠ 0 := fun e ↦ h (by rw [e])
      exact ⟨j0 - 1, by omega⟩
    have hD1 := hkeep rfl (by simp)
    refine dropFirst hp hX hdrop (by decide) (by decide +kernel) (by decide +kernel) first_meets firstRet_meets hj0.le hsome n 0 st1 rfl (leaf_pc his rfl hpc1)
      ((his.reg hM (r := .rbx) (v := .load 0 32 8) (by simp)).trans e24)
      ((his.reg hM (r := .r14) (v := firstS) (by simp)).trans (eQ.trans (by rw [Nat.zero_add])))
      (hD1.congr (fun b ↦ ⟨fun ⟨t, ht, h, hb⟩ ↦ ⟨t, ht, .inl h, hb⟩, fun ⟨t, ht, h, hb⟩ ↦
        ⟨t, ht, Or.resolve_right h (Nat.not_lt_zero t), hb⟩⟩) rfl hD1.rsp hD1.df)

end

public section

/-! ## The scan to the first `None` -/

variable [Host] {c : Ctx} {L : Nat} {ob : BitVec 64} {obl : Nat → List Region} {lv : List Region}
  {σ : RtState} {tb : Option GPowHdr} {d : DataMem}

omit [Host] in
/-- The first index where `P` holds, up to one where it does. -/
theorem first_index {P : Nat → Prop} (j : Nat) (h : P j) : ∃ i ≤ j, P i ∧ ∀ k < i, ¬ P k := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hk : ∃ k < j, P k
    · obtain ⟨k, hk, hP⟩ := hk
      obtain ⟨i, hi, h1, h2⟩ := ih k hk hP
      exact ⟨i, Nat.le_trans hi (Nat.le_of_lt hk), h1, h2⟩
    · exact ⟨j, Nat.le_refl _, h, fun k hkj hP ↦ hk ⟨k, hkj, hP⟩⟩

/-- At the scan, no output is dropped yet. -/
theorem ScanAt.dropped (hX : DropSite c L ob obl [] lv σ tb d) {i : Nat} {st : MachineState}
    (h : ScanAt c L i ob d st) : Dropped c inW L ob obl [] σ d (fun _ ↦ False) st.data :=
  ⟨h.at'.2, h.df, ⟨[], σ, fun b ↦ by simp, (Drops.start hX).write hX (by decide) (by simp) h.kept h.same
    fun _ hq ↦ .inr hq⟩, h.base, h.stop, h.cap⟩

/-- **The scan from output `i`** to 2156, output `j0` the first `None`: R15 its address, no output
dropped. -/
theorem scan_none (hp : PlacedBut 3626 code c.k) (hX : DropSite c L ob obl [] lv σ tb d) {j0 : Nat} (hj0 : j0 < L)
    (hnone : WordAt d (slot ob j0) 8 (2 ^ 64 - 1))
    (hsome : ∀ j < j0, ∃ v, WordAt d (slot ob j) 8 v ∧ v < 2 ^ 63) :
    ∀ (m i : Nat) (st : MachineState), i + m = j0 → ScanAt c L i ob d st →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (c.k + 2156) ∧
        reg st'.data .r15 = slot ob j0 ∧ Dropped c inW L ob obl [] σ d (fun _ ↦ False) st'.data) st := by
  intro m
  induction m with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro i st him hA
    have hi : i < L := by omega
    have hD := hA.dropped hX
    obtain ⟨u, hu0, hcase⟩ : ∃ u, WordAt d (slot ob i) 8 u ∧
        ((i = j0 ∧ u = 2 ^ 64 - 1) ∨ (i < j0 ∧ u < 2 ^ 63)) := by
      rcases Nat.lt_or_ge i j0 with h | h
      · obtain ⟨v, hv, hlt⟩ := hsome i h
        exact ⟨v, hv, .inr ⟨h, hlt⟩⟩
      · obtain rfl : i = j0 := by omega
        exact ⟨_, hnone, .inl ⟨rfl, rfl⟩⟩
    have hu := hD.word hX (by decide) hi hu0
    have hu64 : u < 2 ^ 64 := wordAt8_lt hu
    set env := outEnv c st.data (slot ob i) 0 with henv
    have hwf : env.WFRo := outEnv_wf hX hD hi hu
    have hb1 : env.regions[1]? = some (slot ob i, 8) := rfl
    have ev0 : cNoneO.eval env = decide (u = 2 ^ 64 - 1) := by
      show CmpOp.apply .eq .W64 (env.load 1 0 8) (BitVec.ofNat 64 18446744073709551615) = _
      rw [show env.load 1 0 8 = BitVec.ofNat 64 u from eval_load (by
        rw [Env.base_eq hb1, ProverX64V3Clmul.Trace.add_ofNat_zero]
        exact hu), ProverX64V3Clmul.Trace.eq_apply hu64 (by decide)]
      rfl
    have hm0 : Match env scanS st.data := match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by
        show reg st.data .rsp = c.R - 8#64 + BitVec.ofInt 64 8
        exact hD.rsp.trans (R_sub_add c.R).symm, by
        show reg st.data .r15 = slot ob i + BitVec.ofInt 64 0
        rw [add_ofInt_zero]
        exact hA.r15, trivial⟩ trivial trivial trivial
    refine walk_meetsB hp scan_meets hwf (r := 0) rfl (by decide) hA.at'.1 hm0
      fun sp hsp lf st1 his hl ↦ ?_
    obtain ⟨hM, hc, hpc1⟩ := hl
    have hc' := his.conds hc
    have hrsp : env.base 0 + BitVec.ofInt 64 8 = c.R := by
      rw [henv, outEnv_base0, R_sub_add]
    simp only [scanSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  · -- the first `None`
    have ev : cNoneO.eval env = true := by
      rw [ev0, decide_eq_true_iff]
      omega
    rcases hsp with rfl | rfl | rfl | rfl | rfl
    · obtain rfl : i = j0 := by omega
      refine .done _ ⟨leaf_pc his rfl hpc1, ?_, hD.congr (fun _ ↦ Iff.rfl)
        (hM.dmem_eq_ro hwf his.2.2.1)
        ((his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans hrsp) (hM.df.trans hD.df)⟩
      refine (his.reg hM (r := .r15) (v := .ptr 1 0) (by simp)).trans ?_
      show env.base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb1, add_ofInt_zero]
    · exact absurd (ev.symm.trans hc'.2.1) (by decide)
    · exact absurd (ev.symm.trans hc'.2.2.1) (by decide)
    · exact absurd (ev.symm.trans hc'.2.2.2.1) (by decide)
    · exact absurd (ev.symm.trans hc'.2.2.2.1) (by decide)
  · -- an output before it
    have ev : cNoneO.eval env = false := by
      rw [ev0, decide_eq_false_iff_not]
      omega
    have hLi : L - i = L - (i + 1) + 1 := by omega
    have hmL : outBytes * (L - (i + 1)) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hX.low)
    have evR : rbxS.eval env = BitVec.ofNat 64 (outBytes * (L - (i + 1))) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551032) (reg st.data .rbx) = _
      rw [hA.rbx, hLi, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      show (18446744073709551032 + 584 * (L - (i + 1) + 1)) % 2 ^ 64 =
        584 * (L - (i + 1)) % 2 ^ 64
      omega
    have evM : cMore.eval env = true := by
      show (!CmpOp.apply .eq .W64 (rbxS.eval env) (BitVec.ofNat 64 0)) = true
      rw [evR, ProverX64V3Clmul.Trace.eq_apply hmL (by decide), Bool.not_eq_true',
        decide_eq_false_iff_not]
      show ¬ 584 * (L - (i + 1)) = 0
      omega
    rcases hsp with rfl | rfl | rfl | rfl | rfl
    · exact absurd (ev.symm.trans hc'.1) (by decide)
    · have hd1 : st1.data.dmem = st.data.dmem := hM.dmem_eq_ro hwf his.2.2.1
      refine ih (i + 1) st1 (by omega) ⟨⟨leaf_pc his rfl hpc1,
        (his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans hrsp⟩, hM.df.trans hA.df,
        ((his.reg hM (r := .r15) (v := .ptr 1 584) (by simp)).trans (eval_ptr hb1 584)).trans
          (slot_succ ob i), (his.reg hM (r := .rbx) (v := rbxS) (by simp)).trans evR,
        ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hd1]
      · exact hA.kept
      · exact hA.same
      · exact hA.base
      · exact hA.stop
      · exact hA.cap
    · exact absurd (evM.symm.trans hc'.2.1) (by decide)
    · exact absurd (evM.symm.trans hc'.2.2.1) (by decide)
    · exact absurd (evM.symm.trans hc'.2.2.1) (by decide)

/-! ## The cut at `Fail` -/

variable {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st : MachineState}
  {pg : Nat → BitVec 64} {w : WalkState GPow}

/-- **The drops' site at `Ran`**, no block freed before them. -/
theorem ran_site (hL : Layout c) (hR : Ran c s t yp p n es' bl own σ tb st)
    (hS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem) :
    DropSite c (segmentCount n c.threads) ob obl [] (bl ++ own) σ tb st.data.dmem :=
  ⟨hR.base.sofar, hL.align, hK.keep.env.1, List.mem_append_right _ hS.1, hS.2.2.1,
    fun i hi _ hb ↦ List.mem_append_right _ (hS.2.1 i hi hb), hK.fresh, hK.apart, hK.kitOff,
    fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ (List.not_mem_nil h).elim,
    fun _ _ ⟨_, h, _⟩ ↦ List.not_mem_nil h⟩

/-- **The outputs at `Ran`**, `None` or `Some`. -/
theorem ran_outs {d : DataMem} (hS : RanSegs c yp p n ob pg obl own d) :
    ∀ i < segmentCount n c.threads, OptAt c ob obl d i := fun i hi ↦ by
  obtain ⟨⟨r, -, hsl, -, hhp, hnil, -⟩, -⟩ := hS.2.2.2.2 i hi
  cases ho : (segOut (segMachine c.plan) r).map (·.2) with
  | none =>
    rw [ho] at hsl
    exact .inl ⟨hsl, hnil ho⟩
  | some g =>
    rw [ho] at hsl
    obtain ⟨hH, v, hv, hlt⟩ := hhp g ho
    exact .inr ⟨v, ⟨g, hsl, hH⟩, hv, hlt⟩

/-- **At directive `i0`**, the blocks `xb` freed and outputs dropped, any left owning no block (`hD`, from
the memory `d` where the function's blocks are `bl`, `own` and `xb`): `DropPost`. The frame's words the
run wrote (`W`) are none of the loop head's nor of `OwnHeld`'s. -/
theorem Dropped.post (hL : Layout c) {W : List (Nat × Nat)} (hW : Below W)
    (hWs : ∀ o ∈ slotOffs, OffW W o 8) (hWh : ∀ r ∈ heldW, OffW W r.1 r.2) {xb : List Region}
    (hX : DropSite c (segmentCount n c.threads) ob obl xb lv σ tb d)
    (hlv : ∀ x, x ∈ lv ↔ x ∈ bl ∨ x ∈ own ∨ x ∈ xb) (hsv : Saved c d)
    (hsl : ∃ it, HeadSlots c it d) (hsub : ∀ i < segmentCount n c.threads, obl i ⊆ own)
    (hbo : ∀ y ∈ bl, ∀ z, z ∈ own ∨ z ∈ xb → Apart y.1 y.2 z.1 z.2) (hox : ∀ z ∈ xb, z ∉ own)
    (hlive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2)
    (hdisj : Disjoint (bl ++ own))
    (hheld : ∃ h buf, OwnHeld c yp own (fun b ↦ ∃ i < segmentCount n c.threads, b ∈ obl i) h buf d ∧
      h.ob = ob ∧ h.cap = segmentCount n c.threads)
    {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} (hobj : ObjsHeld c σ tb d w es bl)
    {S : Nat → Prop} {st' : MachineState} {i0 : Nat}
    (hS : ∀ i < segmentCount n c.threads, S i ∨ obl i = [])
    (hpc : st'.pc = Host.addrOf (c.k + i0))
    (hD : Dropped c W (segmentCount n c.threads) ob obl xb σ d S st'.data) :
    ∃ own' σ', own' ⊆ own ∧ (SiteIn c σ tb lv d → SiteIn c σ' tb (bl ++ own') st'.data.dmem) ∧
      WalkMem.LinksKept c.ma d st'.data.dmem ∧ DropPost c yp n i0 w es bl own' σ' tb st' := by
  have hso := hX.sofar
  have hla := hso.apart
  obtain ⟨bs, σ', hbs, D⟩ := hD.run
  have hb := hX.bs_lv hbs
  -- a block given back is one of `xb` or an output's
  have hbs' : ∀ y ∈ bs, (y ∈ own ∨ y ∈ xb) ∧ ∀ z ∈ own, (∀ i < segmentCount n c.threads, z ∉ obl i) →
      y ≠ z := fun y hy ↦ by
    rcases (hbs y).mp hy with h | ⟨i, hi, -, hyi⟩
    · exact ⟨.inr h, fun z hz _ e ↦ hox y h (e ▸ hz)⟩
    · exact ⟨.inl (hsub i hi hyi), fun z _ hzi e ↦ hzi i hi (e ▸ hyi)⟩
  -- the objects' blocks are not given back
  have hblb : ∀ y ∈ bl, y ∉ bs := fun y hy hyb ↦
    not_apart_self (hla.2.2 y (hso.live_of_lv ((hlv y).mpr (.inl hy)))).2.2.2.2.1
      (hbo y hy y (hbs' y hyb).1)
  have hfil : ∀ x, x ∈ own.filter (fun b ↦ decide (b ∉ bs)) ↔ x ∈ own ∧ x ∉ bs := fun x ↦ by
    simp only [List.mem_filter, decide_eq_true_eq]
  have hF : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs)
      (c.virt d) (c.virt st'.data.dmem) :=
    D.fr.mono (fun _ hp ↦ drop_scratch hX hW hp) fun _ hp ↦ hp
  have hso' : Sofar c σ' (bl ++ own.filter fun b ↦ decide (b ∉ bs)) tb st'.data.dmem := by
    refine hso.frees hX.env hb (fun x ↦ ?_) hF D.live D.hole hL
    rw [List.mem_append, hlv x, hfil x]
    constructor
    · rintro (h | h)
      · exact ⟨.inl h, hblb x h⟩
      · exact ⟨.inr (.inl h.1), h.2⟩
    · rintro ⟨h | h | h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, h'⟩
      · exact absurd ((hbs x).mpr (.inl h)) h'
  have fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      OffW W o k → WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) k v := fun hw hon hav ↦
    WordAt.of_agree hw (D.frame_eq hX hW hb hon hav)
  obtain ⟨hsr, hret⟩ := hsv
  have hlen : savedRegs.length = 6 := rfl
  obtain ⟨h, buf, hH, eob, ecap⟩ := hheld
  -- the named blocks are not given back, every output's block is
  have hall : ∀ x ∈ h.all yp.1.g buf, x ∉ bs := fun x hx hxb ↦ by
    rcases (hbs x).mp hxb with h' | ⟨i, hi, -, h'⟩
    · exact hox x h' ((hH.mem x).mpr (.inl hx))
    · exact hH.off x ⟨i, hi, h'⟩ hx
  have hbO : ∀ b ∈ bs, ∀ r : Region, r ∈ σ.live → r ∉ bs → ∀ q, InRange r.1 r.2 q →
      ¬ InRange b.1 b.2 q := fun b hbb r hr hrb q hq hin ↦ by
    have hbl' := hso.live_of_lv (hb b hbb)
    exact not_inRange_of_apart' (apart_of_pairwise hla.2.1 hr hbl' fun e ↦ hrb (e ▸ hbb))
      (hla.2.2 r hr).2.1 (hla.2.2 b hbl').2.1 hq hin
  refine ⟨own.filter fun b ↦ decide (b ∉ bs), σ', fun x hx ↦ ((hfil x).mp hx).1,
    fun h ↦ h.frees hL hso hso' hb (fun x hx ↦ (hlv x).mpr ((List.mem_append.mp hx).imp_right fun h ↦ .inl ((hfil x).mp h).1))
      hF D.live (D.frame_eq hX hW hb (o := 64) (k := 8) (by decide) (hWs 64 (by decide))), linksKept_of fun i hi ↦ ?links,
    { base := ⟨⟨hpc, hD.rsp⟩, hD.df, ⟨fun i hi ↦ fw (hsr i hi) (by omega) fun x hx ↦
          .inr (by have := (hW x hx).2; omega),
        fw (o := 2440) hret (by decide) fun x hx ↦ .inr (by have := (hW x hx).2; omega)⟩, hso'⟩
      slots := hsl.imp fun _ h ↦ slots_of_words (fun hw ho hon ↦ fw hw hon (hWs _ ho)) h
      env := RunEnv.frees hL hso hX.env hb (fun q hq ⟨b, hbb, hin⟩ ↦ ?kit) hF D.live
      objs := ObjsHeld.frees hL hso hX.env hb hobj
        (fun y hy ↦ hso.live_of_lv ((hlv y).mpr (.inl hy))) hblb hF D.live
      ownLive := fun x hx ↦ ?live
      disj := ⟨fun x hx ↦ hdisj.1 x (List.mem_append.mpr ((List.mem_append.mp hx).imp_right
        fun h ↦ ((hfil x).mp h).1)), hdisj.2.sublist (List.filter_sublist.append_left bl)⟩
      held := ⟨h, buf, (hH.agree (fun r hr ↦ D.frame_eq hX hW hb (heldW_le r hr) (hWh r hr))
        (fun i hi ↦ ?counts) fun q ⟨x, hx, hin⟩ ↦ ?tab).sub (fun x ↦ ?mem) (fun _ h ↦ h.elim),
        eob ▸ hD.base, ecap ▸ hD.cap, ecap⟩ }⟩
  case kit =>
    rcases (hbs b).mp hbb with h' | ⟨i, hi, -, h'⟩
    · exact hX.xKit q hq ⟨b, h', hin⟩
    · exact hX.kitOff i hi q hq ⟨b, h', hin⟩
  case live =>
    obtain ⟨hxo, hxb⟩ := (hfil x).mp hx
    exact ⟨(mem_of_swap D.live x).mpr ⟨(hlive x hxo).1, hxb⟩, (hlive x hxo).2⟩
  case links =>
    have hr : (c.ma, WalkMem.memBytes) ∈ objRegions c := by simp [objRegions]
    refine D.get_eq hX hW (hso.obj_safe hL hr (linksW_in hi)) ?_
    rintro ⟨b, hbb, hin⟩
    have hbl' := hso.live_of_lv (hb b hbb)
    exact not_inRange_of_apart' (hso.objsLive _ hr b hbl') (hL.objs_noWrap _ hr)
      (hla.2.2 b hbl').2.1 (linksW_in hi) hin
  case counts =>
    have hr : (c.ra, runBytes) ∈ objRegions c := by simp [objRegions]
    refine D.get_eq hX hW (hso.obj_safe hL hr (countsLen_in hi)) ?_
    rintro ⟨b, hbb, hin⟩
    have hbl' := hso.live_of_lv (hb b hbb)
    exact not_inRange_of_apart' (hso.objsLive _ hr b hbl') (hL.objs_noWrap _ hr)
      (hla.2.2 b hbl').2.1 (countsLen_in hi) hin
  case tab =>
    have hxl := (hlive x (hH.table_sub hx)).1
    refine D.get_eq hX hW (hso.live_safe hxl hin) fun ⟨b, hbb, hin'⟩ ↦ hbO b hbb x hxl
      (hall x (List.mem_append_right _ (List.mem_append_left _ hx))) q hin hin'
  case mem =>
    rw [hfil x, hH.mem x]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.imp_right fun ⟨i, hi, hx⟩ ↦ h2 ?_, fun h1 ↦
      h1.elim (fun h1 ↦ ⟨.inl h1, hall x h1⟩) fun h ↦ h.elim⟩
    exact (hbs x).mpr (.inr ⟨i, hi, (hS i hi).resolve_right fun e ↦ by simp [e] at hx, hx⟩)

/-! ## The walk -/

/-- **Directives 2131 to 4355, some output `None`**: `HeadInDrop`, given `drop_glue::<Out>`'s
contract. -/
theorem headInDrop (hp : PlacedBut 3626 code c.k) (hL : Layout c)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame)) : HeadInDrop c := by
  intro s t yp p n es' bl own σ tb st ob pg obl w hR hsi hbx hS hK hobj hex
  have hX := ran_site hL hR hS hK
  have houts := ran_outs hS
  -- the first `None`
  obtain ⟨j, hj, hn⟩ := hex
  obtain ⟨j0, hle, hnone, hbefore⟩ :=
    first_index (P := fun j ↦ WordAt st.data.dmem (slot ob j) 8 (2 ^ 64 - 1)) j hn
  have hj0 : j0 < segmentCount n c.threads := Nat.lt_of_le_of_lt hle hj
  obtain ⟨hc, hd, ha, hP, -, hcs, -⟩ := hK.keep.pred
  have hpre := ran_inPre hR hbx hS hK hP hcs
  refine (in_scan hp hL hpre).bind fun st1 h1 ↦ ?_
  refine (scan_none hp hX hj0 hnone (fun j hj ↦
    (ran_first hS (Nat.lt_trans hj hj0)).resolve_left fun h ↦ hbefore j hj h.1) j0 0 st1
    (Nat.zero_add _) h1).bind fun st2 ⟨hpc2, h152, hD2⟩ ↦ ?_
  refine (dropPast hp hX hdrop hj0 houts hpc2 h152 hD2).bind fun st3 h3 ↦ ?_
  rcases h3 with h3 | ⟨hpc3, h153, hD3⟩
  · exact .done _ (.inl h3)
  refine (dropMid hp hX hdrop hj0 hK.keep.segs (fun j hj ↦ (houts j (Nat.lt_trans hj hj0)).elim
    (fun h ↦ absurd h.1 (hbefore j hj)) fun ⟨_, h, _⟩ ↦ h) hpc3 h153 hD3).mono fun st4 h4 ↦ ?_
  rcases h4 with h4 | ⟨hpc4, hD4⟩
  · exact .inl h4
  · refine .inr ((hD4.post hL (by decide) (by decide) (by decide) hX (fun x ↦ by simp) hR.base.saved
      hR.slots hS.2.1 (fun y hy z hz ↦ (List.pairwise_append.mp hK.keep.disj.2).2.2 y hy z
        (hz.resolve_right List.not_mem_nil)) (fun _ h ↦ (List.not_mem_nil h).elim) hR.ownLive
      hK.keep.disj hK.held hobj (fun i hi ↦ by
        rcases Nat.lt_trichotomy i j0 with h | rfl | h
        · exact .inl (.inr h)
        · refine .inr ((houts i hi).elim And.right fun ⟨v, _, hv, hlt⟩ ↦ ?_)
          have := hv.2.symm.trans hnone.2
          omega
        · exact .inl (.inl h)) hpc4).imp fun _ ⟨σ', hsub, hs, hl, h⟩ ↦ ⟨σ', hsub, hs hsi, hl, w, es', h⟩)

/-- **Part (d), with its walks**: from `Ran` (2131), with what the dispatch kept (`RanKeep`) and RBX
the outputs' bytes, to the merge of output `0` or, a segment having failed, to `Fail`; or a stop.
Open: `drop_glue::<Out>`'s contract (`hdrop`; its machine proof has no module yet), the merge's words
fit (`hF`, as `headIn`'s). -/
theorem ran_merge [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c)
    (hdrop : OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame))
    (hR : Ran c s t yp p n es' bl own σ tb st)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads))
    (hS : RanSegs c yp p n ob pg obl own st.data.dmem)
    (hK : RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem)
    (hF : ∀ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      Fits s'.1 s'.2.1 gs)
    (hC : RanCounts c ob (segmentCount n c.threads) st.data.dmem) (hpin : ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hln : ObPin.links → ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      (MergeAt c 2241 s t yp p n 0 es' bl own σ tb st' ∧
        MergeHead c s t yp p n 0 es' bl own σ tb st') ∨
      ∃ own' σ', own' ⊆ own ∧ Fail c s t yp p n es' bl own' σ' tb st') st :=
  ran_next hL (headInWalk hp hL) (headInDrop hp hL hdrop) hR hbx hS hK hF hC hpin hsi hln

end

#guard_axioms headInDrop

#guard_axioms ran_merge

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
