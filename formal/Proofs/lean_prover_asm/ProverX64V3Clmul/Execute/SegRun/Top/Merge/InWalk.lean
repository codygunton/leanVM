module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.Ends.Drop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadIn
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Execute.Ends.Drop

/-!
# `segments::run`'s merge (x86-64): the walk from the segments' runs to the first merge

`headInWalk` proves `HeadInWalk` (`Merge.HeadIn`), directives 2131 to 2240 with every output `Some`:

- `wIn` (2131 to 2146): the outputs' `Vec` moved to the frame's words `192` (capacity) and `24`
  (pointer), their end to `104`; to the scan (2147), there being an output;
- `wInScan` (2147 to 2240), at output `i` (R15 its address, RBX the bytes from it on): the output's
  first word is not `-1`; back to 2147 for the next output, or past the last one the merge's setup
  (`nn` the lesser of the prediction's cursors' and steps' counts, below `2 ^ 60`), to 2241.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Execute.SegmentsRun (code jumpTargets)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

open ProverX64V3Clmul.Execute.Ends (LSpec LeafIs meets walk_meetsB leaf_pc R_sub_add cT writesWords)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Trace (eval_load ofNat_toNat' ult_apply add_ofNat_apply add_ofInt_zero)

@[expose] public section

/-! ## The walks' states and leaves -/

/-- At 2131: the frame, whose word `1680` is 16-aligned (`vmovdqa`). -/
def inS : SState := init [2456] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 1688 16]

/-- The writes of 2131 to 2146. -/
def inMem : List Write :=
  [⟨0, 32, 8, .load 0 544 8⟩, ⟨0, 112, 8, .bin .add .W64 (.load 0 544 8) (.reg .rbx)⟩,
    ⟨0, 1744, 8, .lit 0⟩, ⟨0, 1712, 8, .lit 2⟩, ⟨0, 200, 8, .load 0 536 8⟩,
    ⟨0, 1696, 8, .load 0 544 8⟩, ⟨0, 1688, 8, .load 0 536 8⟩, ⟨0, 1704, 8, .load 0 80 8⟩]

/-- 2131's shapes: no output, or the scan. -/
def inSp : List LSpec :=
  [⟨[(cT (.load 0 80 8), true)], .at 2158, inMem, []⟩,
    ⟨[(cT (.load 0 80 8), false)], .at 2147, inMem,
      [(.rsp, .ptr 0 8), (.r15, .load 0 544 8), (.rbx, .reg .rbx)]⟩]

/-- At 2147: the frame and the output's first word (read-only), at R15. -/
def scanS : SState := initRo [1] [2456, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] []

/-- The output is `None`. -/
def cNoneO : SBool := .cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)

/-- The bytes past the output. -/
def rbxS : Sym := .bin .add .W64 (.lit 18446744073709551032) (.reg .rbx)

/-- Another output follows. -/
def cMore : SBool := (SBool.cmp .eq .W64 rbxS (.lit 0)).not

/-- No output (their pointer and end). -/
def cNoOut : SBool := .cmp .eq .W64 (.load 0 32 8) (.load 0 112 8)

/-- `nn = min(at2.cursors.len(), dcur.len())`. -/
def nnS : Sym := .ite (.cmp .ult .W64 (.load 0 384 8) (.load 0 352 8)) (.load 0 384 8) (.load 0 352 8)

/-- `nn` past the capacity limit. -/
def cBig : SBool :=
  .and (SBool.cmp .ult .W64 nnS (.lit 1152921504606846975)).not
    (SBool.cmp .eq .W64 nnS (.lit 1152921504606846975)).not

/-- The bounds' count less one, saturating. -/
def lastS : Sym :=
  .ite (SBool.cmp .ult .W64 (.load 0 88 8) (.lit 1)).not (.bin .sub .W64 (.load 0 88 8) (.lit 1))
    (.lit 0)

/-- The setup's writes. -/
def setMem : List Write :=
  [⟨0, 184, 8, .load 0 32 8⟩, ⟨0, 248, 8, .lit 0⟩,
    ⟨0, 256, 8, .bin .and .W64 (.bin .mul .W64 nnS (.lit 8)) (.lit 9223372036854775744)⟩,
    ⟨0, 960, 8, .bin .and .W64 (.lit 1152921504606846968) nnS⟩, ⟨0, 264, 8, .load 0 376 8⟩,
    ⟨0, 488, 8, .load 0 344 8⟩, ⟨0, 700, 4, .load 0 428 4⟩, ⟨0, 704, 4, .load 0 364 4⟩,
    ⟨0, 708, 4, .load 0 424 4⟩, ⟨0, 904, 4, .load 0 360 4⟩, ⟨0, 232, 8, nnS⟩,
    ⟨0, 320, 8, .bin .mul .W64 nnS (.lit 8)⟩, ⟨0, 432, 8, lastS⟩, ⟨0, 24, 8, .load 0 80 8⟩]

/-- 2147's shapes: a `None`; the next output; past the last, no output, `nn` too large, 2241. -/
def scanSp : List LSpec :=
  [⟨[(cNoneO, true)], .at 2156, [], [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]⟩,
    ⟨[(cMore, true), (cNoneO, false)], .at 2147, [],
      [(.rsp, .ptr 0 8), (.r15, .ptr 1 584), (.rbx, rbxS)]⟩,
    ⟨[(cNoOut, true), (cMore, false), (cNoneO, false)], .at 3625, [⟨0, 24, 8, .load 0 80 8⟩], []⟩,
    ⟨[(cBig, true), (cNoOut, false), (cMore, false), (cNoneO, false)], .at 4952,
      [⟨0, 232, 8, nnS⟩, ⟨0, 320, 8, .bin .mul .W64 nnS (.lit 8)⟩, ⟨0, 432, 8, lastS⟩,
        ⟨0, 24, 8, .load 0 80 8⟩], []⟩,
    ⟨[(cBig, false), (cNoOut, false), (cMore, false), (cNoneO, false)], .at 2241, setMem,
      [(.rsp, .ptr 0 8)]⟩]

/-- A walk's writes as `writesWords` reads them. -/
def wsOf (l : List Write) : List (Nat × Nat × Nat × Sym) := l.map fun w ↦ (w.r, w.off, w.n, w.v)

end

section

set_option Elab.async false

sym_walk wIn := run code jumpTargets [2147, 2158] 2131 inS

sym_walk wInScan := run code jumpTargets [2147, 2156, 2241, 3625, 4952] 2147 scanS

theorem in_meets : ∃ lv, run code jumpTargets [2147, 2158] 2131 inS = some lv ∧
    meets lv inSp = true := ⟨_, wIn, by decide⟩

public theorem scan_meets : ∃ lv, run code jumpTargets [2147, 2156, 2241, 3625, 4952] 2147 scanS = some lv ∧
    meets lv scanSp = true := ⟨_, wInScan, by decide⟩

end

public section

variable [Host] {c : Ctx}

/-- **A leaf whose writes lie in the frame's words `W`.** -/
theorem within_words {env : Env} {S : SState} {m : MachineData} (hM : Match env S m)
    (hwf : env.WFRo) (hb0 : env.regions[0]? = some (c.R - 8#64, 2456))
    (hnw : NoWrap (c.R - 8#64) 2456) {W : List (Nat × Nat)}
    (hW : ∀ w ∈ W, 0 < w.2 ∧ w.1 + w.2 ≤ 2448)
    (h : writesWithin S (W.map fun w ↦ (0, w.1 + 8, w.1 + 8 + w.2)) = true) :
    SameOutside env.mem0 m.dmem (InWords c W) := by
  refine fun q hq ↦ hM.sameOutside_within hwf h q ?_
  rintro ⟨w', hw', b, sz, hb, h1, h2⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
  dsimp only at hb h1 h2
  rw [hb0] at hb
  cases hb
  obtain ⟨hw0, hw1⟩ := hW w hw
  refine hq ⟨w, hw, ?_⟩
  unfold NoWrap at hnw
  have e1 : (c.R + BitVec.ofNat 64 w.1).toNat = (c.R - 8#64).toNat + (w.1 + 8) := by
    rw [← frame_add c w.1, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := w.1 + 8) (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1]
  omega

/-- **A word a leaf wrote** in the frame, of value `v`. -/
theorem frame_written {env : Env} {S : SState} {m : MachineData} (hM : Match env S m)
    (hb0 : env.regions[0]? = some (c.R - 8#64, 2456)) {l : List Write} (hl : S.mem = l)
    (hws : writesWords l (wsOf l) = true) {o k v : Nat} {x : Sym} (hx : ⟨0, o + 8, k, x⟩ ∈ l)
    (hok : o + 8 + k ≤ 2456) (hev : x.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64)
    (hvk : v < 256 ^ k) : WordAt m.dmem (c.R + BitVec.ofNat 64 o) k v := by
  subst hl
  have h := ProverX64V3Clmul.Execute.Ends.Match.word_written hM hws
    (List.mem_map.mpr ⟨_, hx, rfl⟩) hb0 hok
  rw [frame_add, hev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hvk] at h
  exact h

/-- A frame word's value, `k ≤ 8` bytes. -/
theorem frame_loadK {E : Env} (h0 : E.base 0 = c.R - 8#64) {o k v : Nat}
    (h : WordAt E.mem0 (c.R + BitVec.ofNat 64 o) k v) : E.load 0 (o + 8) k = BitVec.ofNat 64 v :=
  eval_load (by rw [h0, frame_add]; exact h)

omit [Host] in
/-- A 4-byte word's value is below `2 ^ 32`. -/
theorem word4_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 256 ^ 4 := by
  rw [← h.2]
  exact wordOf_lt_pow d a 4

omit [Host] in
/-- `AND` of two words. -/
theorem and_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a &&& b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left ha)]

omit [Host] in
/-- An output's address. -/
theorem slot_nat {ob : BitVec 64} {L i : Nat} (h : ob.toNat + outBytes * L < 2 ^ 64) (hi : i ≤ L) :
    (slot ob i).toNat = ob.toNat + outBytes * i := by
  have hle : outBytes * i ≤ outBytes * L := Nat.mul_le_mul_left _ hi
  unfold slot
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := outBytes * i) (by omega),
    Nat.mod_eq_of_lt (by omega)]

variable {L nc nd : Nat} {ob cp dp : BitVec 64} {fp nf sr dn : Nat}

/-- **At the scan's output `i`** (2147), from memory `d`: R15 its address, RBX the bytes from it on,
memory `d`'s but for `inW`'s words, the outputs' words set. -/
structure ScanAt (c : Ctx) (L i : Nat) (ob : BitVec 64) (d : DataMem) (st : MachineState) : Prop where
  at' : c.At 2147 st
  df : st.data.df = false
  r15 : reg st.data .r15 = slot ob i
  rbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * (L - i))
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (InWords c inW)
  base : WordAt st.data.dmem (c.R + 24#64) 8 ob.toNat
  stop : WordAt st.data.dmem (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * L)).toNat
  cap : WordAt st.data.dmem (c.R + 192#64) 8 L

/-- **From 2131 to the scan** at output `0`. -/
theorem in_scan (hp : PlacedBut 3626 code c.k) (hL : Layout c) {st : MachineState}
    (h : InPre c L nc nd ob cp dp fp nf sr dn st) :
    Eventually (step1 Host.exe) (ScanAt c L 0 ob st.data.dmem) st := by
  obtain ⟨hm, hnw⟩ := h.frame
  let env : Env := Env.ofMachine st.data [(c.R - 8#64, 2456)] (fun _ ↦ 0)
    (Host.addrOf (c.k + 0)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hm, hnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2456) := rfl
  have hbase : env.base 0 = c.R - 8#64 := Env.base_eq hb0
  have hal : ((alignFactAt 0 1688 16).1.eval env).toNat < (alignFactAt 0 1688 16).2 := by
    have hb : (c.R - 8#64).toNat % 16 = 8 := by rw [c.R_sub8]; exact toNat_sub2448_mod16 hL.align
    show (BinOp.apply .and .W64 ((Sym.ptr 0 ((1688 : Nat) : Int)).eval env)
      (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr hb0 1688]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      toNat_add_mod16 hb (by decide)]
    decide
  have hm0 : Match env inS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = c.R - 8#64 + BitVec.ofInt 64 8
    exact h.at'.2.trans (R_sub_add c.R).symm, trivial⟩ trivial ⟨hal, trivial⟩ trivial
  have l72 : env.load 0 80 8 = BitVec.ofNat 64 L := frame_loadK hbase (o := 72) h.num
  have l528 : env.load 0 536 8 = BitVec.ofNat 64 L := frame_loadK hbase (o := 528) h.vec.1
  have l536 : env.load 0 544 8 = ob := (frame_loadK hbase (o := 536) h.vec.2).trans (ofNat_toNat' ob)
  have hLlt : L < 2 ^ 64 := wordAt8_lt h.num
  have hpos := h.pos
  have hz : (cT (.load 0 80 8)).eval env = false := by
    rw [Ends.cT_eval]
    show decide (env.load 0 80 8 = 0) = false
    rw [l72]
    exact decide_eq_false fun e ↦ by have := (Ends.ofNat_eq_zero hLlt).mp e; omega
  refine walk_meetsB hp in_meets hwf (r := 0) rfl (by decide) h.at'.1 hm0
    fun sp hsp lf st' his hl ↦ .done _ ?_
  obtain ⟨hM, hc, hpc⟩ := hl
  have hc' := his.conds hc
  simp only [inSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl
  · have := hc'.1.symm.trans hz
    cases this
  have hmS : lf.S.mem = inMem := his.2.2.1
  have hws : writesWords inMem (wsOf inMem) = true := by decide
  have fw : ∀ {o k v : Nat} {x : Sym}, ⟨0, o + 8, k, x⟩ ∈ inMem → o + 8 + k ≤ 2456 →
      x.eval env = BitVec.ofNat 64 v → v < 2 ^ 64 → v < 256 ^ k →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) k v :=
    fun hx hok hev hv hvk ↦ frame_written hM hb0 hmS hws hx hok hev hv hvk
  have hrbx : reg st'.data .rbx = reg st.data .rbx := his.reg hM (r := .rbx) (v := .reg .rbx) (by simp)
  refine ⟨⟨leaf_pc his rfl hpc, (his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans ?_⟩,
    hM.df.trans h.df, (his.reg hM (r := .r15) (v := .load 0 544 8) (by simp)).trans ?_,
    hrbx.trans h.rbx, hM.kept_ro hwf,
    within_words hM hwf hb0 hnw (by decide) (by unfold writesWithin; rw [hmS]; decide), ?_, ?_, ?_⟩
  · show env.base 0 + BitVec.ofInt 64 8 = c.R
    rw [hbase, R_sub_add]
  · show env.load 0 544 8 = slot ob 0
    rw [l536]
    unfold slot
    rw [Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  · exact fw (o := 24) (x := .load 0 544 8) (by decide) (by decide)
      (l536.trans (ofNat_toNat' ob).symm) ob.isLt ob.isLt
  · refine fw (o := 104) (x := .bin .add .W64 (.load 0 544 8) (.reg .rbx)) (by decide)
      (by decide) ?_ (BitVec.isLt _) (BitVec.isLt _)
    show BinOp.apply .add .W64 (env.load 0 544 8) (reg st.data .rbx) = _
    rw [l536, h.rbx, ProverX64V3Clmul.Trace.add_apply, ofNat_toNat']
  · exact fw (o := 192) (x := .load 0 536 8) (by decide) (by decide) l528 hLlt hLlt

/-- **The scan from output `i`** to 2241: every output is `Some`. -/
theorem inScan_walk (hp : PlacedBut 3626 code c.k) {d : DataMem} {st0 : MachineState} (hd : st0.data.dmem = d)
    (h : InPre c L nc nd ob cp dp fp nf sr dn st0)
    (hsome : ∀ j < L, ∃ v, WordAt st0.data.dmem (slot ob j) 8 v ∧ v < 2 ^ 63) :
    ∀ (m i : Nat) (st : MachineState), i + m = L → 0 < m → ScanAt c L i ob d st →
      Eventually (step1 Host.exe) (InPost c L nc nd ob cp dp fp nf sr dn d) st := by
  subst hd
  obtain ⟨hmF, hnwF⟩ := h.frame
  have hlow := h.obLow
  have hLlt : L < 2 ^ 64 := wordAt8_lt h.num
  have hnc : nc < 2 ^ 64 := wordAt8_lt h.curs.2
  have hnd : nd < 2 ^ 64 := wordAt8_lt h.dcurs.2
  have hsm := h.small
  have hL1 : L + 1 < 2 ^ 64 := wordAt8_lt h.bnds
  have hRb : (c.R - 8#64).toNat + 2456 ≤ 2 ^ 64 := hnwF
  have hlow' : ob.toNat + 584 * L < 2 ^ 64 := h.obLow
  have hap : Apart (c.R - 8#64) 2456 ob (584 * L) := h.obOff
  unfold Apart at hap
  have hwB : ∀ w ∈ inW, 0 < w.2 ∧ w.1 + w.2 ≤ 2448 := by decide
  -- the frame's bytes off `inW`'s words
  have foff : ∀ {d' : DataMem}, SameOutside st0.data.dmem d' (InWords c inW) → ∀ {o k v : Nat},
      WordAt st0.data.dmem (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 → OffW inW o k →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v := by
    intro d' hs o k v hw hok hav
    refine WordAt.of_agree hw fun j hj ↦ hs _ ?_
    rintro ⟨w, hw', hin⟩
    have hwB' := hwB w hw'
    have hwo := hav w hw'
    have ea : ∀ t < 2448, (c.R + BitVec.ofNat 64 t).toNat = (c.R - 8#64).toNat + (t + 8) := by
      intro t ht
      rw [← frame_add c t, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := t + 8) (by omega), Nat.mod_eq_of_lt (by omega)]
    have e1 := ea w.1 (by omega)
    have e2 := ea (o + j) (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1,
      BitVec.add_assoc, ← BitVec.ofNat_add, e2] at hin
    omega
  -- an output's bytes are off the frame
  have ooff : ∀ {d' : DataMem}, SameOutside st0.data.dmem d' (InWords c inW) → ∀ i < L, ∀ {v : Nat},
      WordAt st0.data.dmem (slot ob i) 8 v → WordAt d' (slot ob i) 8 v := by
    intro d' hs i hi v hw
    refine WordAt.of_agree hw fun j hj ↦ hs _ ?_
    rintro ⟨w, hw', hin⟩
    have hwB' := hwB w hw'
    have e1 : (c.R + BitVec.ofNat 64 w.1).toNat = (c.R - 8#64).toNat + (w.1 + 8) := by
      rw [← frame_add c w.1, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (a := w.1 + 8) (by omega), Nat.mod_eq_of_lt (by omega)]
    have hs1 : (slot ob i).toNat = ob.toNat + 584 * i := slot_nat hlow hi.le
    have e2 : (slot ob i + BitVec.ofNat 64 j).toNat = ob.toNat + 584 * i + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hs1, Nat.mod_eq_of_lt (a := j) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at hin
    omega
  intro m
  induction m with
  | zero => intro i st _ h0; omega
  | succ m ih =>
  intro i st him _ hA
  have hi : i < L := by omega
  have hs1 : (slot ob i).toNat = ob.toNat + 584 * i := slot_nat hlow hi.le
  obtain ⟨u, hu0, hu63⟩ := hsome i hi
  have hu := ooff hA.same i hi hu0
  let env : Env := { Env.ofMachine st.data [(c.R - 8#64, 2456), (slot ob i, 8)] (fun _ ↦ 0)
    (Host.addrOf (c.k + 0)).toBitVec with roRegions := [1] }
  have h01 : Apart (c.R - 8#64) 2456 (slot ob i) 8 := by
    unfold Apart
    omega
  have hwf : env.WFRo := (Env.wf_of (env := env)
    ⟨⟨fun j hj ↦ hA.kept _ (hmF j hj), hnwF⟩, ⟨hu.1, show (slot ob i).toNat + 8 ≤ 2 ^ 64 by omega⟩, trivial⟩
    (List.pairwise_pair.mpr h01)).toWFRo
  have hb0 : env.regions[0]? = some (c.R - 8#64, 2456) := rfl
  have hb1 : env.regions[1]? = some (slot ob i, 8) := rfl
  have hbase : env.base 0 = c.R - 8#64 := Env.base_eq hb0
  have hm0 : Match env scanS st.data := match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by
      show reg st.data .rsp = c.R - 8#64 + BitVec.ofInt 64 8
      exact hA.at'.2.trans (R_sub_add c.R).symm, by
      show reg st.data .r15 = slot ob i + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      exact hA.r15, trivial⟩ trivial trivial trivial
  -- the values the walk reads
  have fl : ∀ {o k v : Nat}, WordAt st0.data.dmem (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      OffW inW o k → env.load 0 (o + 8) k = BitVec.ofNat 64 v := fun hw hok hav ↦
    frame_loadK hbase (foff hA.same hw hok hav)
  have l72 : env.load 0 80 8 = BitVec.ofNat 64 L := fl (o := 72) h.num (by decide) (by decide)
  have l80 : env.load 0 88 8 = BitVec.ofNat 64 (L + 1) :=
    fl (o := 80) h.bnds (by decide) (by decide)
  have l344 : env.load 0 352 8 = BitVec.ofNat 64 nc :=
    fl (o := 344) h.curs.2 (by decide) (by decide)
  have l376 : env.load 0 384 8 = BitVec.ofNat 64 nd :=
    fl (o := 376) h.dcurs.2 (by decide) (by decide)
  have l336 : env.load 0 344 8 = BitVec.ofNat 64 cp.toNat :=
    fl (o := 336) h.curs.1 (by decide) (by decide)
  have l368 : env.load 0 376 8 = BitVec.ofNat 64 dp.toNat :=
    fl (o := 368) h.dcurs.1 (by decide) (by decide)
  have l352 : env.load 0 360 4 = BitVec.ofNat 64 fp :=
    fl (o := 352) h.regs.1 (by decide) (by decide)
  have l356 : env.load 0 364 4 = BitVec.ofNat 64 nf :=
    fl (o := 356) h.regs.2.1 (by decide) (by decide)
  have l416 : env.load 0 424 4 = BitVec.ofNat 64 sr :=
    fl (o := 416) h.regs.2.2.1 (by decide) (by decide)
  have l420 : env.load 0 428 4 = BitVec.ofNat 64 dn :=
    fl (o := 420) h.regs.2.2.2 (by decide) (by decide)
  have l24 : env.load 0 32 8 = BitVec.ofNat 64 ob.toNat := frame_loadK hbase (o := 24) hA.base
  have l104 : env.load 0 112 8 = ob + BitVec.ofNat 64 (outBytes * L) :=
    (frame_loadK hbase (o := 104) hA.stop).trans (ofNat_toNat' _)
  have lu : env.load 1 0 8 = BitVec.ofNat 64 u := eval_load (by
    rw [Env.base_eq hb1, ProverX64V3Clmul.Trace.add_ofNat_zero]
    exact hu)
  -- the conditions
  have ev0 : cNoneO.eval env = false := by
    show CmpOp.apply .eq .W64 (env.load 1 0 8) (BitVec.ofNat 64 18446744073709551615) = false
    rw [lu, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    exact decide_eq_false (by omega)
  have evR : rbxS.eval env = BitVec.ofNat 64 (outBytes * m) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551032) (reg st.data .rbx) = _
    rw [hA.rbx, add_ofNat_apply, show L - i = m + 1 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    show (18446744073709551032 + 584 * (m + 1)) % 2 ^ 64 = 584 * m % 2 ^ 64
    omega
  have hmL : outBytes * m < 2 ^ 64 := by
    show 584 * m < 2 ^ 64
    omega
  have evM : cMore.eval env = !decide (m = 0) := by
    show (!CmpOp.apply .eq .W64 (rbxS.eval env) (BitVec.ofNat 64 0)) = _
    rw [evR, ProverX64V3Clmul.Trace.eq_apply hmL (by decide)]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    show 584 * m = 0 ↔ m = 0
    omega
  refine walk_meetsB hp scan_meets hwf (r := 0) rfl (by decide) hA.at'.1 hm0
    fun sp hsp lf st' his hl ↦ ?_
  obtain ⟨hM, hc, hpc⟩ := hl
  have hc' := his.conds hc
  simp only [scanSp, List.mem_cons, List.not_mem_nil, or_false] at hsp
  rcases hsp with rfl | rfl | rfl | rfl | rfl
  · -- a `None`
    have := hc'.1.symm.trans ev0
    cases this
  · -- the next output
    have hm : 0 < m := by
      have hc1 := hc'.1.symm.trans evM
      rcases Nat.eq_zero_or_pos m with e | e
      · rw [e] at hc1
        simp at hc1
      · exact e
    have hmS : lf.S.mem = [] := his.2.2.1
    have hsameA : ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q := fun q ↦
      within_words (c := c) (W := []) hM hwf hb0 hnwF (by decide)
        (by unfold writesWithin; rw [hmS]; rfl) q (by rintro ⟨w, hw, -⟩; cases hw)
    have kw : ∀ {a : BitVec 64} {k v : Nat}, WordAt st.data.dmem a k v → WordAt st'.data.dmem a k v :=
      fun hw ↦ WordAt.of_agree hw fun j _ ↦ hsameA _
    refine ih (i + 1) st' (by omega) hm
      ⟨⟨leaf_pc his rfl hpc, (his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans ?_⟩,
        hM.df.trans hA.df, (his.reg hM (r := .r15) (v := .ptr 1 584) (by simp)).trans ?_,
        (his.reg hM (r := .rbx) (v := rbxS) (by simp)).trans ?_,
        fun q hq ↦ by rw [hsameA q]; exact hA.kept q hq,
        fun q hq ↦ (hsameA q).trans (hA.same q hq), kw hA.base, kw hA.stop, kw hA.cap⟩
    · show env.base 0 + BitVec.ofInt 64 8 = c.R
      rw [hbase, R_sub_add]
    · refine (eval_ptr hb1 584).trans ?_
      unfold slot
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
      rfl
    · rw [evR, show L - (i + 1) = m by omega]
  · -- no output
    have hc1 : CmpOp.apply .eq .W64 (env.load 0 32 8) (env.load 0 112 8) = true := hc'.1
    rw [l24, l104, ofNat_toNat', eq64_apply, decide_eq_true_iff] at hc1
    have hn := congrArg BitVec.toNat hc1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := outBytes * L) (by omega),
      Nat.mod_eq_of_lt hlow] at hn
    have h0 : 0 < outBytes * L := by
      show 0 < 584 * L
      omega
    omega
  all_goals
    have evN : nnS.eval env = BitVec.ofNat 64 (min nc nd) := by
      show (if CmpOp.apply .ult .W64 (env.load 0 384 8) (env.load 0 352 8) = true then
        env.load 0 384 8 else env.load 0 352 8) = _
      rw [l376, l344, ult_apply hnd hnc]
      by_cases hlt : nd < nc
      · rw [ite_eq_left (decide_eq_true hlt), Nat.min_eq_right hlt.le]
      · rw [ite_eq_right (by simp [hlt]), Nat.min_eq_left (Nat.le_of_not_lt hlt)]
    have hmn : min nc nd < 2 ^ 64 := Nat.lt_trans hsm (by decide)
  · -- `nn` too large
    have hc1 : (!CmpOp.apply .ult .W64 (nnS.eval env) (BitVec.ofNat 64 1152921504606846975) &&
      !CmpOp.apply .eq .W64 (nnS.eval env) (BitVec.ofNat 64 1152921504606846975)) = true := hc'.1
    rw [evN, ult_apply hmn (by decide), ProverX64V3Clmul.Trace.eq_apply hmn (by decide)] at hc1
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc1
    omega
  · -- the merge's setup
    have hmS : lf.S.mem = setMem := his.2.2.1
    have hws : writesWords setMem (wsOf setMem) = true := by decide
    have hs2 : SameOutside st.data.dmem st'.data.dmem (InWords c inW) :=
      within_words hM hwf hb0 hnwF (by decide) (by unfold writesWithin; rw [hmS]; decide)
    have hs3 : SameOutside st.data.dmem st'.data.dmem (InWords c (setMem.map fun w ↦
        (w.off - 8, w.n))) :=
      within_words hM hwf hb0 hnwF (by decide) (by unfold writesWithin; rw [hmS]; decide)
    have fw : ∀ {o k v : Nat} {x : Sym}, ⟨0, o + 8, k, x⟩ ∈ setMem → o + 8 + k ≤ 2456 →
        x.eval env = BitVec.ofNat 64 v → v < 2 ^ 64 → v < 256 ^ k →
        WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) k v :=
      fun hx hok hev hv hvk ↦ frame_written hM hb0 hmS hws hx hok hev hv hvk
    -- the outputs' words, which the setup does not write
    have kw : ∀ {o v : Nat}, WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 v → o + 8 ≤ 2448 →
        OffW (setMem.map fun w ↦ (w.off - 8, w.n)) o 8 →
        WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) 8 v := by
      intro o v hw hok hav
      refine WordAt.of_agree hw fun j hj ↦ hs3 _ ?_
      rintro ⟨w, hw', hin⟩
      have hwB' := (show ∀ w ∈ setMem.map fun w ↦ (w.off - 8, w.n), 0 < w.2 ∧ w.1 + w.2 ≤ 2448 by
        decide) w hw'
      have hwo := hav w hw'
      have ea : ∀ t < 2448, (c.R + BitVec.ofNat 64 t).toNat = (c.R - 8#64).toNat + (t + 8) := by
        intro t ht
        rw [← frame_add c t, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (a := t + 8) (by omega), Nat.mod_eq_of_lt (by omega)]
      have e1 := ea w.1 (by omega)
      have e2 := ea (o + j) (by omega)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1,
        BitVec.add_assoc, ← BitVec.ofNat_add, e2] at hin
      omega
    have ev8 : (Sym.bin .mul .W64 nnS (.lit 8)).eval env = BitVec.ofNat 64 (8 * min nc nd) := by
      show BinOp.apply .mul .W64 (nnS.eval env) (BitVec.ofNat 64 8) = _
      rw [evN, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
    have h8 : 8 * min nc nd < 2 ^ 64 := by omega
    have and_lt : ∀ {a b : Nat}, a < 2 ^ 64 → a &&& b < 2 ^ 64 := fun ha ↦
      Nat.lt_of_le_of_lt Nat.and_le_left ha
    refine .done _ ⟨⟨leaf_pc his rfl hpc, (his.reg hM (r := .rsp) (v := .ptr 0 8) (by simp)).trans ?_⟩,
      hM.df.trans hA.df, fun q hq ↦ hM.kept_ro hwf q (hA.kept q hq),
      fun q hq ↦ (hs2 q hq).trans (hA.same q hq),
      ⟨kw hA.base (by decide) (by decide), kw hA.stop (by decide) (by decide),
        fw (o := 16) (x := .load 0 80 8) (by decide) (by decide) l72 hLlt hLlt,
        kw hA.cap (by decide) (by decide)⟩,
      ⟨fw (o := 224) (x := nnS) (by decide) (by decide) evN hmn hmn,
        fw (o := 312) (x := .bin .mul .W64 nnS (.lit 8)) (by decide) (by decide) ev8 h8 h8,
        fw (o := 952) (x := .bin .and .W64 (.lit 1152921504606846968) nnS) (by decide)
          (by decide) ?_ (and_lt hmn) (and_lt hmn),
        fw (o := 248) (x := .bin .and .W64 (.bin .mul .W64 nnS (.lit 8)) (.lit 9223372036854775744))
          (by decide) (by decide) ?_ (and_lt h8) (and_lt h8),
        fw (o := 896) (x := .load 0 360 4) (by decide) (by decide) l352
          (Nat.lt_trans (word4_lt h.regs.1) (by decide)) (word4_lt h.regs.1),
        fw (o := 696) (x := .load 0 364 4) (by decide) (by decide) l356
          (Nat.lt_trans (word4_lt h.regs.2.1) (by decide)) (word4_lt h.regs.2.1),
        fw (o := 700) (x := .load 0 424 4) (by decide) (by decide) l416
          (Nat.lt_trans (word4_lt h.regs.2.2.1) (by decide)) (word4_lt h.regs.2.2.1),
        fw (o := 692) (x := .load 0 428 4) (by decide) (by decide) l420
          (Nat.lt_trans (word4_lt h.regs.2.2.2) (by decide)) (word4_lt h.regs.2.2.2)⟩,
      ⟨fw (o := 480) (x := .load 0 344 8) (by decide) (by decide) l336 cp.isLt cp.isLt,
        fw (o := 256) (x := .load 0 376 8) (by decide) (by decide) l368 dp.isLt dp.isLt⟩,
      fw (o := 424) (x := lastS) (by decide) (by decide) ?_ hLlt hLlt,
      ⟨fw (o := 240) (x := .lit 0) (by decide) (by decide) rfl (by decide) (by decide),
        fw (o := 176) (x := .load 0 32 8) (by decide) (by decide) l24 ob.isLt ob.isLt⟩⟩
    · show env.base 0 + BitVec.ofInt 64 8 = c.R
      rw [hbase, R_sub_add]
    · show BinOp.apply .and .W64 (BitVec.ofNat 64 1152921504606846968) (nnS.eval env) = _
      rw [evN, and_nat (by decide) hmn, Nat.and_comm]
    · show BinOp.apply .and .W64 ((Sym.bin .mul .W64 nnS (.lit 8)).eval env)
        (BitVec.ofNat 64 9223372036854775744) = _
      rw [ev8, and_nat h8 (by decide)]
    · show (if (!CmpOp.apply .ult .W64 (env.load 0 88 8) (BitVec.ofNat 64 1)) = true then
        BinOp.apply .sub .W64 (env.load 0 88 8) (BitVec.ofNat 64 1) else BitVec.ofNat 64 0) = _
      rw [l80, ult_apply hL1 (by decide), ite_eq_left (by simp)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _

/-- **Directives 2131 to 2240, every output `Some`**: `HeadInWalk`. -/
theorem headInWalk (hp : PlacedBut 3626 code c.k) (hL : Layout c) : HeadInWalk c :=
  fun L _ _ _ _ _ _ _ _ _ _ h hs ↦ (in_scan hp hL h).bind fun st' hA ↦
    inScan_walk hp rfl h hs L 0 st' (Nat.zero_add _) h.pos hA

end

#guard_axioms headInWalk

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
