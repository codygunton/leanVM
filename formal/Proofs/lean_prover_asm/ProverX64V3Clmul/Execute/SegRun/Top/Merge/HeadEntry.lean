module

public import ProverX64V3Clmul.Execute.SegRun.Top.Ghosts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public import ProverX64V3Clmul.Trace.Common

/-!
# `merge`'s head in `segments::run` (x86-64): from the cut `MergeHead j` to its template

`at2_head`: the machine at `Top.MergeHead j` (`2241`) is at the merge's first template `cHead`
(`Merge.HeadCuts`), with the shared ghosts (`baseGhosts`) and the head's own (`headOwn`: output
`j`'s address, `bounds[j + 1]`'s, the words `mw` reads), for any facts `P` that hold there.

The template's own regions are windows of two blocks of the function's own (`MergeHead`'s `own`):
output `j` (`584` bytes at `slot ob j`) in the outputs' block, `bounds[j + 1]` in the bounds'
block. A block of the function's own is apart from every base region (`apart_base`): from the
frame and the objects by `MergeHead.objs`, from the GOT slots by `GotSlots`, from the constant
pools by `Sofar.lv_not_runRo`, from the plan's header and `TOPOLOGY` by `Sofar.lv_not_entry0`; so
its bytes are outer memory (`out_of_apart`), and so are a window's (`apart_win`, `inRange_win`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier (Region Disjoint)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount)

open ProverX64V3Clmul.Hints (get?_of_wordAt byteOf_eq' GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Execute.ExecOnce (runRoData)

open ProverX64V3Clmul.Trace (eval_load apart_of_not_inRange ofNat_toNat' add_apply add_ofNat_apply
  mul_apply)

/-- `omega` with `2 ^ 64` generalized (rule 34). -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

@[expose] public section

/-- **The head's own ghosts** at memory `d`: output `j` at `o` (45), `bounds[j + 1]`'s address
`bnd` (46), the words of output `j` (51 to 55) and of the `Mem` at `ma` (64 to 66) that `mw` reads. -/
def headOwn (d : DataMem) (o ma bnd : BitVec 64) (k : Nat) : BitVec 64 :=
  if k = 45 then o else if k = 46 then bnd
  else if k = 51 then BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 8) 8)
  else if k = 52 then BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 16) 8)
  else if k = 53 then BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 276) 4)
  else if k = 54 then BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 408) 8)
  else if k = 55 then BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 416) 8)
  else if k = 64 then BitVec.ofNat 64 (wordOf d (ma + BitVec.ofNat 64 736) 8)
  else if k = 65 then BitVec.ofNat 64 (wordOf d (ma + BitVec.ofNat 64 8) 8)
  else if k = 66 then BitVec.ofNat 64 (wordOf d (ma + BitVec.ofNat 64 16) 8)
  else 0

end

/-! ## Windows of a range -/

public section

/-- A window's start, in a non-wrapping range. -/
theorem win_toNat {x : BitVec 64} {n off : Nat} (hnw : NoWrap x n) (h : off < n) :
    (x + BitVec.ofNat 64 off).toNat = x.toNat + off :=
  toNat_add_ofNat x off (by unfold NoWrap at hnw; omega64)

/-- A window of a range does not wrap. -/
theorem noWrap_win {x : BitVec 64} {n off m : Nat} (hnw : NoWrap x n) (hm : 0 < m)
    (h : off + m ≤ n) : NoWrap (x + BitVec.ofNat 64 off) m := by
  have e := win_toNat hnw (show off < n by omega)
  unfold NoWrap at hnw ⊢
  rw [e]
  omega64

/-- A window of mapped bytes is mapped. -/
theorem mapped_win {d : DataMem} {x : BitVec 64} {n off m : Nat} (hm : Mapped d x n)
    (h : off + m ≤ n) : Mapped d (x + BitVec.ofNat 64 off) m := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hm _ (by omega)

/-- A window of a range apart from `y` is apart from `y`. -/
theorem apart_win {x y : BitVec 64} {n off m k : Nat} (hnw : NoWrap x n) (hm : 0 < m)
    (h : off + m ≤ n) (hap : Apart x n y k) : Apart (x + BitVec.ofNat 64 off) m y k := by
  have e := win_toNat hnw (show off < n by omega)
  unfold Apart at hap ⊢
  rw [e]
  omega

/-- A window's byte is the range's. -/
theorem inRange_win {x : BitVec 64} {n off m i : Nat} (hn : n < 2 ^ 64) (h : off + m ≤ n)
    (hi : i < m) : InRange x n (x + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt hn (by omega)

/-- `Apart` both ways. -/
theorem apart_swap {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

/-- Two distinct members of a list of pairwise apart ranges are apart. -/
theorem pairwise_apart {l : List Region} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {x y : Region} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact ha _ hy'
    · exact apart_swap (ha _ hx')
    · exact ih hl hx' hy'

/-- The bytes of `n` from `a`, `i < n`, at `a + o + i` with `o + i` added first. -/
theorem get?_word {d : DataMem} {b : BitVec 64} {off n i : Nat}
    (hm : Mapped d (b + BitVec.ofNat 64 off) n) (hn : n ≤ 8) (hi : i < n) :
    d.get? (b + BitVec.ofNat 64 (off + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 off) n)) i) := by
  have hlt : wordOf d (b + BitVec.ofNat 64 off) n < 2 ^ 64 :=
    (wordOf_lt_pow _ _ n).trans_le ((Nat.pow_le_pow_right (by decide) hn).trans_eq (by norm_num))
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, get?_of_wordAt ⟨hm, rfl⟩ hi, byteOf_eq',
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

end

/-! ## A block of the function's own and the base regions -/

public section

variable [Kraken.Labels] {c : Ctx}

/-- **A range apart from the writable regions is outer memory.** -/
theorem out_of_apart (hL : Layout c) {x : Region} (hx : NoWrap x.1 x.2)
    (hap : ∀ w ∈ wrs c, Apart w.1 w.2 x.1 x.2) {q : BitVec 64} (hq : InRange x.1 x.2 q) :
    Out c q := by
  rintro ⟨w, hw, hin⟩
  have hwn : NoWrap w.1 w.2 := by
    obtain ⟨r, -, hr⟩ := wIdx_of_wrs hw
    exact hL.noWrap w (List.mem_of_getElem? hr)
  exact notInRange_of_apart (hap w hw) hwn hx hin hq

/-- **A live block of the call, apart from the writable regions, is apart from every base
region.** -/
theorem apart_base (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) {x : Region} (hxl : x ∈ lv) (hxσ : x ∈ σ.live)
    (hx : 0 < x.2) (hwrs : ∀ w ∈ wrs c, Apart w.1 w.2 x.1 x.2) :
    ∀ b ∈ Top.baseRegions c, Apart x.1 x.2 b.1 b.2 := by
  have hgot : ∀ l ∈ runtimeSyms, Apart x.1 x.2 (gotAddr l) 8 := fun l hl ↦
    apart_of_not_inRange hx (by decide) fun i hi hin ↦ h.got.2.1 x hxσ l hl i hi hin
  have hentry : ∀ b : Region, b = (c.pl, 48) ∨ b = (addrOf ProverAsm.Runtime.topologyLabel, 20) →
      Apart x.1 x.2 b.1 b.2 := fun b hb ↦
    apart_of_not_inRange hx (by rcases hb with rfl | rfl <;> exact Nat.succ_pos _) fun i hi hin ↦
      h.lv_not_entry0 hL hxl ⟨b, by rcases hb with rfl | rfl <;> simp,
        inRange_of_lt (by rcases hb with rfl | rfl <;> norm_num) hi⟩ hin
  have hro : ∀ q ∈ runRoData, Apart x.1 x.2 (addrOf q.1) 16 := fun q hq ↦
    apart_of_not_inRange hx (by decide) fun i hi hin ↦ h.lv_not_runRo hL hxl hq hi hin
  intro b hb
  simp only [Top.baseRegions, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact apart_swap (hwrs (c.R - 8#64, 2456) (by simp [wrs]))
  · exact apart_swap (hwrs (c.res, 104) (by simp [wrs]))
  · exact hentry (c.pl, 48) (.inl rfl)
  · exact apart_swap (hwrs (c.ma, 768) (by simp [wrs]))
  · exact apart_swap (hwrs (c.ra, 288) (by simp [wrs]))
  · exact apart_swap (hwrs (c.la, 24) (by simp [wrs]))
  · exact hgot "malloc" (by decide)
  · exact hgot "free" (by decide)
  · exact hgot "calloc" (by decide)
  · exact hgot "bcmp" (by decide)
  · exact hro (".LCPI485_0", _) List.mem_cons_self
  · exact hro (".LCPI485_1", _) (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hentry (addrOf ProverAsm.Runtime.topologyLabel, 20) (.inr rfl)

end

/-! ## The entry -/

public section

variable [Host] {c : Ctx}

/-- **The merge's head at its template**: from `MergeHead j` (`2241`), the machine is at `cHead`
with the shared ghosts and the head's own (`headOwn`: output `j` at `slot ob j`, `bounds[j + 1]`
at `bp + 8 (j + 1)`), for facts `P` that hold at every such choice with `IN_TASK` at `it`
(`HeadSlots`), output `j`'s address at the frame's word `176` and the bounds' at `112`. -/
theorem at2_head [ObPin] {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Layout c)
    (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ it ob bp, HeadSlots c it st.data.dmem →
      WordAt st.data.dmem (c.R + 176#64) 8 (slot ob j).toNat →
      WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat →
      P (baseGhosts c it (headOwn st.data.dmem (slot ob j) c.ma
        (bp + BitVec.ofNat 64 (8 * (j + 1))))) st.data) :
    ∃ g, At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead P g st c.rel := by
  obtain ⟨it, hs⟩ := hM.slots
  obtain ⟨bp, hbp, -, -, hbo, -, -⟩ := hM.bounds
  obtain ⟨s', gs, w, ob, obl, -, hlen, hj, -, -, -, -, hob, -, -, -, -, h240, h176⟩ := hM.model
  rw [← hlen] at hbo
  set d := st.data.dmem with hd
  set L := gs.length with hL'
  set o := slot ob j with ho
  set bnd := bp + BitVec.ofNat 64 (8 * (j + 1)) with hbnd
  set g := baseGhosts c it (headOwn d o c.ma bnd) with hgdef
  have hg : BaseG c it g := baseG_baseGhosts c it _
  have hso := hM.base.sofar
  -- the two blocks of the function's own: the outputs' and the bounds'
  set O : Region := (ob, outBytes * L) with hO
  set B : Region := (bp, 8 * (L + 1)) with hB
  have hlvO : O ∈ bl ++ own := List.mem_append_right _ hob
  have hlvB : B ∈ bl ++ own := List.mem_append_right _ hbo
  have hσO : O ∈ σ.live := (hM.ownLive O hob).1
  have hσB : B ∈ σ.live := (hM.ownLive B hbo).1
  obtain ⟨hmO, hnwO, -, hltO, hposO, -⟩ := hso.apart.2.2 O hσO
  obtain ⟨hmB, hnwB, -, hltB, hposB, -⟩ := hso.apart.2.2 B hσB
  -- the frame and the objects are apart from them (`MergeHead.objs`)
  obtain ⟨-, hpw⟩ := hM.objs.1
  have hpw' : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((c.R - 8#64, 2456) :: (c.res, ProverX64V3Clmul.Execute.SegRun.walkResBytes) ::
        (c.ma, ProverX64V3Clmul.Execute.WalkMem.memBytes) ::
        (c.ra, ProverX64V3Clmul.Execute.SegRun.runBytes) :: (c.la, 24) :: (bl ++ own)) := by
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using hpw
  obtain ⟨hF, hpw1⟩ := List.pairwise_cons.mp hpw'
  obtain ⟨hRs, hpw2⟩ := List.pairwise_cons.mp hpw1
  obtain ⟨hMa, hpw3⟩ := List.pairwise_cons.mp hpw2
  obtain ⟨hRa, hpw4⟩ := List.pairwise_cons.mp hpw3
  obtain ⟨hLa, hpw5⟩ := List.pairwise_cons.mp hpw4
  have hwrs : ∀ x ∈ bl ++ own, ∀ v ∈ wrs c, Apart v.1 v.2 x.1 x.2 := fun x hx v hv ↦ by
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact hF x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hx))))
    · exact hRs x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    · exact hMa x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    · exact hRa x (List.mem_cons_of_mem _ hx)
    · exact hLa x hx
  have hbaseO := apart_base hL hso hlvO hσO hposO (hwrs O hlvO)
  have hbaseB := apart_base hL hso hlvB hσB hposB (hwrs B hlvB)
  have hOB : Apart O.1 O.2 B.1 B.2 := pairwise_apart hpw5 hlvO hlvB fun e ↦ by
    have h2 : outBytes * L = 8 * (L + 1) := congrArg Prod.snd e
    unfold outBytes at h2
    omega
  -- output `j`'s window and `bounds[j + 1]`'s
  have hjL : j < L := hj
  have hOw : 584 * j + 584 ≤ outBytes * L := by
    show 584 * j + 584 ≤ 584 * L
    omega
  have hBw : 8 * (j + 1) + 8 ≤ 8 * (L + 1) := by omega
  have hOlt : outBytes * L < 2 ^ 64 := lt_of_lt_of_le hltO (by norm_num)
  have hBlt : 8 * (L + 1) < 2 ^ 64 := lt_of_lt_of_le hltB (by norm_num)
  have ho' : o = ob + BitVec.ofNat 64 (584 * j) := rfl
  have hmo : Mapped d o 584 := mapped_win hmO hOw
  have hnwo : NoWrap o 584 := noWrap_win hnwO (by decide) hOw
  have hmb : Mapped d bnd 8 := mapped_win hmB hBw
  have hnwb : NoWrap bnd 8 := noWrap_win hnwB (by decide) hBw
  have hoIn : ∀ i < 584, InRange O.1 O.2 (o + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_win (x := ob) hOlt hOw hi
  have hbIn : ∀ i < 8, InRange B.1 B.2 (bnd + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_win (x := bp) hBlt hBw hi
  have hoBase : ∀ b ∈ Top.baseRegions c, Apart o 584 b.1 b.2 := fun b hb ↦
    apart_win hnwO (by decide) hOw (hbaseO b hb)
  have hbBase : ∀ b ∈ Top.baseRegions c, Apart bnd 8 b.1 b.2 := fun b hb ↦
    apart_win hnwB (by decide) hBw (hbaseB b hb)
  have hob' : Apart o 584 bnd 8 :=
    apart_swap (apart_win hnwB (by decide) hBw (apart_swap (apart_win hnwO (by decide) hOw hOB)))
  -- the template's regions and environment
  have hR : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  have g45 : g 45 = o := by rw [hgdef, baseGhosts_own (by decide)]; simp [headOwn]
  have g46 : g 46 = bnd := by rw [hgdef, baseGhosts_own (by decide)]; simp [headOwn]
  have hb0 : (cHead.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cHead.regions g)[0]? = _ by rw [hR]; rfl)
  have hb3 : (cHead.envAt c.k g st.data).base 3 = c.ma :=
    Env.base_eq (n := 768) (show (cHead.regions g)[3]? = _ by rw [hR]; rfl)
  have hb13 : (cHead.envAt c.k g st.data).base 13 = o :=
    Env.base_eq (n := 584) (show (cHead.regions g)[13]? = _ by rw [hR, g45]; rfl)
  have hb14 : (cHead.envAt c.k g st.data).base 14 = bnd :=
    Env.base_eq (n := 8) (show (cHead.regions g)[14]? = _ by rw [hR, g46]; rfl)
  have frAdd : ∀ o : Nat, c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o :=
    fun o ↦ by
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
        BitVec.sub_add_cancel]
  have hmM : Mapped d c.ma 768 := hM.objs.2.2.1
  have e0 : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x ↦ BitVec.add_zero x
  refine ⟨g, at2_of_base hM.base hL hg hs (C := cHead) rfl (fun r hr ↦ by cases hr)
    (fun q hq ↦ by cases hq) ?_ ?_ (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun q hq ↦ by cases hq) ?_ (hP it ob bp hs h176 hbp)⟩
  · -- the words `mw` reads
    intro w hw i hi
    simp only [mw, outW, memW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only at hi ⊢
    · rw [hb13, show (Sym.var 51).eval (cHead.envAt c.k g st.data) = g 51 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 51 =
          BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 8) 8) by simp [headOwn]]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hi
    · rw [hb13, show (Sym.var 52).eval (cHead.envAt c.k g st.data) = g 52 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 52 =
          BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 16) 8) by simp [headOwn]]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hi
    · rw [hb13, show (Sym.var 53).eval (cHead.envAt c.k g st.data) = g 53 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 53 =
          BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 276) 4) by simp [headOwn]]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hi
    · rw [hb13, show (Sym.var 54).eval (cHead.envAt c.k g st.data) = g 54 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 54 =
          BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 408) 8) by simp [headOwn]]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hi
    · rw [hb13, show (Sym.var 55).eval (cHead.envAt c.k g st.data) = g 55 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 55 =
          BitVec.ofNat 64 (wordOf d (o + BitVec.ofNat 64 416) 8) by simp [headOwn]]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hi
    · rw [hb3, show (Sym.var 65).eval (cHead.envAt c.k g st.data) = g 65 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 65 =
          BitVec.ofNat 64 (wordOf d (c.ma + BitVec.ofNat 64 8) 8) by simp [headOwn]]
      exact get?_word (mapped_win hmM (by decide)) (by decide) hi
    · rw [hb3, show (Sym.var 66).eval (cHead.envAt c.k g st.data) = g 66 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 66 =
          BitVec.ofNat 64 (wordOf d (c.ma + BitVec.ofNat 64 16) 8) by simp [headOwn]]
      exact get?_word (mapped_win hmM (by decide)) (by decide) hi
    · rw [hb3, show (Sym.var 64).eval (cHead.envAt c.k g st.data) = g 64 from rfl, hgdef,
        baseGhosts_own (by decide), show headOwn d o c.ma bnd 64 =
          BitVec.ofNat 64 (wordOf d (c.ma + BitVec.ofNat 64 736) 8) by simp [headOwn]]
      exact get?_word (mapped_win hmM (by decide)) (by decide) hi
  · -- the aliases: output `j` at the frame's word `176`, `bounds[j + 1]`
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (fl 176 8).eval (cHead.envAt c.k g st.data) =
        (cHead.envAt c.k g st.data).base 13 + BitVec.ofInt 64 0
      rw [hb13, e0]
      have l176 : (cHead.envAt c.k g st.data).load 0 (176 + 8) 8 = BitVec.ofNat 64 o.toNat :=
        eval_load (by rw [hb0, frAdd]; exact h176)
      show (cHead.envAt c.k g st.data).load 0 (176 + 8) 8 = o
      rw [l176, ofNat_toNat']
    · show (boundAddr).eval (cHead.envAt c.k g st.data) =
        (cHead.envAt c.k g st.data).base 14 + BitVec.ofInt 64 0
      rw [hb14, e0]
      have l112' : (cHead.envAt c.k g st.data).load 0 (112 + 8) 8 = BitVec.ofNat 64 bp.toNat :=
        eval_load (by rw [hb0, frAdd]; exact hbp)
      have l112 : (cHead.envAt c.k g st.data).load 0 (112 + 8) 8 = bp := by
        rw [l112', ofNat_toNat']
      have l240 : (cHead.envAt c.k g st.data).load 0 (240 + 8) 8 = BitVec.ofNat 64 j :=
        eval_load (by rw [hb0, frAdd]; exact h240)
      show BinOp.apply .add .W64 ((cHead.envAt c.k g st.data).load 0 (112 + 8) 8)
          (BinOp.apply .mul .W64 (BinOp.apply .add .W64
            ((cHead.envAt c.k g st.data).load 0 (240 + 8) 8) (BitVec.ofNat 64 1))
            (BitVec.ofNat 64 8)) = bnd
      rw [l112, l240, add_ofNat_apply, ProverX64V3Clmul.Trace.mul_apply, add_apply, hbnd,
        Nat.mul_comm]
  · -- the template's own regions: windows of the function's own blocks
    intro r b m hr hr'
    have hbase : ∀ r2 b2 m2, r2 < 13 → (cHead.regions g)[r2]? = some (b2, m2) →
        (b2, m2) ∈ Top.baseRegions c := fun r2 b2 m2 hr2 h2 ↦ by
      rw [hR, List.getElem?_append_left (by rw [baseRegions_length]; exact hr2)] at h2
      exact List.mem_of_getElem? h2
    have hown : ∀ r2 b2 m2, 13 ≤ r2 → (cHead.regions g)[r2]? = some (b2, m2) →
        (r2 = 13 ∧ b2 = o ∧ m2 = 584) ∨ (r2 = 14 ∧ b2 = bnd ∧ m2 = 8) := fun r2 b2 m2 hr2 h2 ↦ by
      rw [hR, List.getElem?_append_right (by rw [baseRegions_length]; exact hr2),
        baseRegions_length, g45, g46] at h2
      rcases (show r2 - 13 = 0 ∨ r2 - 13 = 1 ∨ 2 ≤ r2 - 13 by omega) with e | e | e
      · rw [e] at h2
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact .inl ⟨by omega, rfl, rfl⟩
      · rw [e] at h2
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact .inr ⟨by omega, rfl, rfl⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at h2; cases h2
    rcases hown r b m hr hr' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨hmo, hnwo, fun r2 b2 m2 hne h2 _ ↦ ?_, fun i hi ↦
        .inl (out_of_apart hL hnwO (hwrs O hlvO) (hoIn i hi))⟩
      by_cases hr2 : r2 < 13
      · exact hoBase _ (hbase r2 b2 m2 hr2 h2)
      · rcases hown r2 b2 m2 (by omega) h2 with ⟨e, -, -⟩ | ⟨-, rfl, rfl⟩
        · exact absurd e hne
        · exact hob'
    · refine ⟨hmb, hnwb, fun r2 b2 m2 hne h2 _ ↦ ?_, fun i hi ↦
        .inl (out_of_apart hL hnwB (hwrs B hlvB) (hbIn i hi))⟩
      by_cases hr2 : r2 < 13
      · exact hbBase _ (hbase r2 b2 m2 hr2 h2)
      · rcases hown r2 b2 m2 (by omega) h2 with ⟨-, rfl, rfl⟩ | ⟨e, -, -⟩
        · exact apart_swap hob'
        · exact absurd e hne

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
