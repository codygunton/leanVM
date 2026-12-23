module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Walks
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: a leaf's writes to the machine

A leaf whose writes are exactly a list (`wrOk`): frame words off the rows' area and the machine's
own words. From the cut's machine on its segment, the leaf's is on its segment as the model's next
stage, given that stage held in the leaf's memory (`leaf_seg`).

- `Seg.writeX`: `Seg.write` with the tables' facts carried;
- `frame_lim`, `inLim_limOf`, `keep_word`: the writes' ranges as numbers, a word they miss kept;
- `out_pgt`, `slot_fresh`: the page table's slot of a page, a new region at `P1`, `P2`;
- `Seg.held`: the machine at a cut held, with its frame.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The ranges of a list of writes, as `wrOk` checks them. -/
abbrev limOf (ws : List Write) : List (Nat × Nat × Nat) := ws.map fun w ↦ (w.r, w.off, w.off + w.n)

end

public section

/-- **The writes' ranges as numbers.** -/
theorem inLim_limOf {env : Env} {ws : List Write} {p : BitVec 64} :
    InLim env (limOf ws) p ↔ ∃ w ∈ ws, ∃ b sz, env.regions[w.r]? = some (b, sz) ∧
      b.toNat + w.off ≤ p.toNat ∧ p.toNat < b.toNat + (w.off + w.n) := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
    exact ⟨w, hw, h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, h⟩

/-- **A write's range in a known region**: its bytes from the region's base plus its offset. -/
theorem lim_range {env : Env} {q : Nat} {b : BitVec 64} {sz : Nat}
    (hq : env.regions[q]? = some (b, sz)) (hnw : NoWrap b sz) {w : Write} (hwr : w.r = q)
    (hn : w.off + w.n ≤ sz) {b' : BitVec 64} {sz' : Nat} {p : BitVec 64}
    (hb : env.regions[w.r]? = some (b', sz')) (h1 : b'.toNat + w.off ≤ p.toNat)
    (h2 : p.toNat < b'.toNat + (w.off + w.n)) : InRange (b + BitVec.ofNat 64 w.off) w.n p := by
  rw [hwr, hq, Option.some.injEq, Prod.mk.injEq] at hb
  rw [← hb.1] at h1 h2
  unfold NoWrap at hnw
  have e : (b + BitVec.ofNat 64 w.off).toNat = b.toNat + w.off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact inRange_nat (by rw [e]; exact h1) (by rw [e]; omega)

/-! ## The leaves' values -/

section eval

variable [Kraken.Labels] {env : Env}

/-- A cell's count plus one (`cnt1`). -/
theorem cnt1_val {q x : Nat} (hl : (Sym.load q 24 4).eval env = BitVec.ofNat 64 x)
    (hx : x + 1 < 2 ^ 32) : (cnt1 q).eval env = BitVec.ofNat 64 (x + 1) := by
  have hl' : env.load q 24 4 = BitVec.ofNat 64 x := hl
  apply BitVec.eq_of_toNat_eq
  simp only [cnt1, Sym.eval, hl', BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `counts = max(counts, count + 1)` (`ctsS`). -/
theorem ctsS_eval {q x y : Nat} (hl : (Sym.load q 24 4).eval env = BitVec.ofNat 64 x)
    (hc : (Sym.load 1 260 4).eval env = BitVec.ofNat 64 y) (hx : x + 1 < 2 ^ 32)
    (hy : y < 2 ^ 32) : ((ctsS q).eval env).toNat = max y (x + 1) := by
  have h1 := cnt1_val hl hx
  have hc' : env.load 1 260 4 = BitVec.ofNat 64 y := hc
  simp only [ctsS, Sym.eval, SBool.eval, h1, hc', ult32 (low32_ofNat _) (low32_ofNat _) hx hy,
    eq32 (low32_ofNat _) (low32_ofNat _) hx hy]
  by_cases h : x + 1 < y <;> by_cases h' : x + 1 = y <;>
    simp [h, h', UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth] <;> omega

/-- `nbump + 1` (`nbS`). -/
theorem nbS_eval {x : Nat} (hl : (Sym.load 1 265 1).eval env = BitVec.ofNat 64 x)
    (hx : x + 1 < 256) : (nbS.eval env).toNat = x + 1 := by
  have hl' : env.load 1 265 1 = BitVec.ofNat 64 x := hl
  simp only [nbS, Sym.eval, hl', BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The abandoned flag or'ed** with `state ≠ written` of the cell at region `q` (`abS`). -/
theorem abS_eval {q : Nat} {ab : Bool} {st : ProverAsm.Model.Execute.CellState}
    (hl : (Sym.load 1 264 1).eval env = BitVec.ofNat 64 (if ab then 1 else 0))
    (hs : (Sym.load q 28 1).eval env = BitVec.ofNat 64 (stateCode st)) :
    ((abS q).eval env).toNat = if (ab || decide (st ≠ .written)) then 1 else 0 := by
  have hl' : env.load 1 264 1 = BitVec.ofNat 64 (if ab then 1 else 0) := hl
  have hs' : env.load q 28 1 = BitVec.ofNat 64 (stateCode st) := hs
  simp only [abS, Sym.eval, SBool.eval, hl', hs', BinOp.apply, low8_replaceLow]
  cases ab <;> cases st <;> decide

/-- **The tag's byte** (`112(%rsp)`): zero for `XOR`. -/
theorem tag_eval {isXor : Bool} (h : env.vars 59 = BitVec.ofNat 64 (tagOf isXor)) :
    (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 59)) (.lit 0)).eval env = isXor := by
  simp only [SBool.eval, Sym.eval, h]
  cases isXor <;> decide

end eval

/-- A lane's bits. -/
theorem ofNat_lane (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- **A word's lanes from its cell**: the three loads of the cell at region `q`. -/
theorem lanes_cell [Kraken.Labels] {env : Env} {q : Nat} {a : BitVec 64}
    {x : ProverAsm.Model.Execute.Cell} (hb : env.base q = a) (hc : CellAt env.mem0 a x) :
    (Sym.load q 0 8).eval env = x.word.c0.lane.toBitVec ∧
      (Sym.load q 8 8).eval env = x.word.c1.lane.toBitVec ∧
      (Sym.load q 16 8).eval env = x.word.c2.lane.toBitVec := by
  refine ⟨?_, ?_, ?_⟩
  · rw [load_of hb (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hc.c0),
      ofNat_lane]
  · rw [load_of hb hc.c1, ofNat_lane]
  · rw [load_of hb hc.c2, ofNat_lane]

/-- **A sum's lanes** are the factors' xor'ed. -/
theorem lanesOf_add (a b : LeanVM.Parameters.E) :
    lanesOf (a + b) = ProverAsm.FieldE.F192.add (lanesOf a) (lanesOf b) :=
  (congrArg lanesOf (ProverAsm.FieldE.toE_add (lanesOf a) (lanesOf b))).symm

/-- **`XOR`'s lanes**: `b`'s xor'ed with `a`'s, as the code forms them. -/
theorem lanes_xor {g : Nat → BitVec 64} {a b : LeanVM.Parameters.E} {x0 x1 x2 : BitVec 64}
    (hb : ⟨x0, x1, x2⟩ = lanesOf b) (ha : LanesAt g 25 26 27 a) :
    (⟨BinOp.apply .xor .W64 x0 (g 25), BinOp.apply .xor .W64 x1 (g 26),
      BinOp.apply .xor .W64 x2 (g 27)⟩ : ProverAsm.FieldE.F192) = lanesOf (a + b) := by
  unfold LanesAt at ha
  rw [lanesOf_add, ← ha, ← hb]
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, ProverAsm.FieldE.F192.add]
  rw [BitVec.xor_comm x0, BitVec.xor_comm x1, BitVec.xor_comm x2]

variable [Host] {k : Nat} {r : RC}

namespace RC

variable {sc sc' : SegMem GPow} {d d' : MachineData}

/-- **`Seg.write` with the tables' facts**: the machine's own writes, the facts `X` of the
tables before giving `X'` after. -/
theorem Seg.writeX (P : r.Pre) {X X' : SegHdrs → Prop} (hS : r.Seg sc X d)
    (hr : rspOf d = r.c.R) (hdf : d.df = false) {Y : BitVec 64 → Prop} (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem fun p ↦ Y p ∨
      (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p))
    (hown : sc'.seg.own = sc.seg.own) (hg : sc'.mem.g = sc.mem.g)
    (hX : ∀ {σc hc tbc}, SegHeld σc d.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc →
      FrameOk σc d.dmem r.c.R r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc → X hc →
      (∀ p, Y p → SegW r.c.sa hc sc.seg r.c.pg r.c.n p) ∧
      SegHeld σc d'.dmem r.c.sa hc sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc ∧ X' hc) :
    r.Seg sc' X' d' := by
  obtain ⟨hown0, σc, hc, tbc, hs, hXc⟩ := hS
  have O := Seg.on P hs hr hdf
  have F := (Seg.frameOk P hs).1
  have H := O.held
  obtain ⟨hXw, hH, hX'⟩ := hX H F hXc
  have hnwP : ∀ i < r.c.n, NoWrap (r.c.pg i) (cellBytes * pageCells) := fun i hi ↦
    H.disj.1 _ (by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))))))
  have hs2 : SegStep r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      r.W σc hc sc' tbc d d' :=
    SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 H.live hk hw
      (fun p hp ↦ hp.elim (fun h ↦ .inl (hXw p h)) fun h ↦ .inr (.inr h))
      (fun p hp ho ↦ hp.elim
        (fun h ↦ H.notOwned p (segW_regions (hXw p h) hnwP) ho)
        fun h ↦ F.notOwned p ⟨_, List.mem_singleton_self _, h.1⟩ ho)
      (fun l hl i hi hp ↦ hp.elim
        (fun h ↦ by
          obtain ⟨x, hx, hin⟩ := segW_regions (ga := r.c.ga) (pgt := r.c.pgt) (gh := r.c.gh)
            (t := sc.mem.g) (hXw _ h) hnwP
          exact H.got x hx l hl i hi hin)
        fun h ↦ F.got l hl i hi h.1)
      hH hg
  refine ⟨hown.trans hown0, σc, hc, tbc, (SegStep.trans P.on.rt.2.2.1 P.on.held.live hs hs2 hown0
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← P.pre.rsp]; exact h1) h2).mono
    fun p hp ↦ hp.elim id id, hX'⟩

/-- **The machine at a cut, held**: its tables' facts, its frame apart. -/
theorem Seg.held (P : r.Pre) {X : SegHdrs → Prop} (hS : r.Seg sc X d) (hr : rspOf d = r.c.R)
    (hdf : d.df = false) :
    ∃ σc hc tbc, SegHeld σc d.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc ∧
      FrameOk σc d.dmem r.c.R r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc ∧ X hc := by
  obtain ⟨-, σc, hc, tbc, hs, hX⟩ := hS
  exact ⟨σc, hc, tbc, (Seg.on P hs hr hdf).held, (Seg.frameOk P hs).1, hX⟩

/-- **A write range of region 0 below the rows' area** is a frame byte off the rows. -/
theorem frame_lim (P : r.Pre) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : Gh r.c r.isXor r.aa r.ab r.ac g) {dd : MachineData}
    {ws : List Write} (hF : ws.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 1160)) = true)
    {p : BitVec 64} (hp : InLim (A.envAt k g dd) (limOf ws) p) :
    InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := inLim_limOf.1 hp
  have hw' := List.all_eq_true.mp hF w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  obtain ⟨h0, hn⟩ := hw'
  rw [h0, regions_gh (k := k) hrs hg] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨h8, e8, hnw⟩ := frame_bounds P
  rw [e8] at h1 h2
  refine ⟨show InRange (r.c.R - 8#64) 2808 p from
    inRange_nat (by rw [e8]; omega) (by rw [e8]; omega), fun hr ↦ ?_⟩
  have := frame_nat P (o := 1152) (k := 304) (by decide) (by decide) (rowsArea_wide hr)
  omega

/-- **A leaf's exact writes `ws`, from a cut on its segment**: each a frame word below the rows'
area (`wsF`) or a word of the machine (`wsM`); the machine `sc'` held in the leaf's memory, given
the cut's held with memory changed on its footprint only in `wsM`'s ranges. -/
theorem leaf_seg (P : r.Pre) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A Q g st) {X X' : SegHdrs → Prop}
    (hS : r.Seg sc X st.data) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    {ws wsF wsM : List Write} (hw : wrOk S ws = true) (hsplit : ∀ w ∈ ws, w ∈ wsF ∨ w ∈ wsM)
    (hF : wsF.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 1160)) = true)
    (hown : sc'.seg.own = sc.seg.own) (hgg : sc'.mem.g = sc.mem.g)
    (hX : ∀ {σc hc tbc},
      SegHeld σc st.data.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc → X hc →
      Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (limOf ws)) →
      (∀ p, Foot r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc p →
        ¬ InLim (A.envAt k g st.data) (limOf wsM) p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      (∀ p, InLim (A.envAt k g st.data) (limOf wsM) p → SegW r.c.sa hc sc.seg r.c.pg r.c.n p) ∧
      SegHeld σc st'.data.dmem r.c.sa hc sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc ∧ X' hc) :
    r.Seg sc' X' st'.data := by
  have hr := cut_rsp hrs hArsp hA
  have hdf : st.data.df = false := hA.p.2.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hsame : SameOutside st.data.dmem st'.data.dmem
      (InLim (A.envAt k g st.data) (limOf ws)) := write_same hm hA.wf hw
  have hsplit' : ∀ p, InLim (A.envAt k g st.data) (limOf ws) p →
      InLim (A.envAt k g st.data) (limOf wsF) p ∨ InLim (A.envAt k g st.data) (limOf wsM) p :=
    fun p hp ↦ by
      obtain ⟨w, hw, h⟩ := inLim_limOf.1 hp
      exact (hsplit w hw).imp (fun h' ↦ inLim_limOf.2 ⟨w, h', h⟩) fun h' ↦ inLim_limOf.2 ⟨w, h', h⟩
  have hfr := fun p (h : InLim (A.envAt k g st.data) (limOf wsF) p) ↦ frame_lim P hrs hA.p.1 hF h
  refine Seg.writeX P hS hr hdf (Y := InLim (A.envAt k g st.data) (limOf wsM)) hk
    (fun p hp ↦ hsame p fun hin ↦ hp ((hsplit' p hin).elim (fun h ↦ .inr (hfr p h)) .inl))
    hown hgg fun {σc hc tbc} H F hXc ↦ hX H hXc hk hsame fun p hfoot hn ↦ hsame p fun hin ↦
      (hsplit' p hin).elim (fun h ↦ foot_not_frame H F hfoot (hfr p h).1) hn

/-- **A word the leaf's writes miss** is the cut's. -/
theorem keep_word {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}
    (hwf : (A.envAt k g st.data).WFRo) {ws : List Write}
    (hsame : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (limOf ws)))
    {q : Nat} {b : BitVec 64} {nA : Nat} (hq : (A.regions g)[q]? = some (b, nA)) {o n v : Nat}
    (hn : o + n ≤ nA) (hav : avoid A.toCut q o (o + n) (limOf ws) = true)
    (hwd : WordAt st.data.dmem (b + BitVec.ofNat 64 o) n v) :
    WordAt st'.data.dmem (b + BitVec.ofNat 64 o) n v :=
  hwd.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame _ (not_inLim hwf hq hn hav (by omega) (by omega))

/-- The segment, region 1 of a cut over the frame, the segment and the lookup. -/
theorem reg1 {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {g : Nat → BitVec 64} (hg : Gh r.c r.isXor r.aa r.ab r.ac g) :
    (A.regions g)[1]? = some (r.c.sa, 272) := by
  rw [Cut.regions_get, hrs]
  simp [rsFS, hg.sa]

/-- **The page table is not the callees' outer memory.** -/
theorem out_pgt (P : r.Pre) : ∀ i < 8 * r.c.n, ¬ r.O (r.c.pgt + BitVec.ofNat 64 i) := by
  have H := P.hf
  exact FrameAddress.not_out H
    (H.on.held.disj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self), ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (FrameAddress.below_of_window H (H.on.stack _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))
    (fun x hx ↦ (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1
      H.on.held.disj.2).2).2).1 x (by rcases List.mem_append.1 hx with h | h <;> simp [h]))
    (fun x hx ↦ H.on.held.offTable x (by
      rw [List.mem_singleton.1 hx]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- **The page table's slot of page `j`**, region 3 of `P1`, `P2`: new at the edge, read-only. -/
theorem slot_fresh (P : r.Pre) {B : Cut2} (hrs : B.rs = rsFS ++ [(60, 8)]) (hro : B.ro = [2, 3])
    (hborn : B.born = []) {g' : Nat → BitVec 64} (hg : Gh r.c r.isXor r.aa r.ab r.ac g') {j : Nat}
    (hj : j < r.c.n) (h60 : g' 60 = r.c.pgt + BitVec.ofNat 64 (8 * j)) {σc : RtState}
    {hc : SegHdrs} {tbc : Option GPowHdr}
    (H : SegHeld σc d.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc)
    (F : FrameOk σc d.dmem r.c.R r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc) :
    Fresh2 r.m d r.O B g' 3 := by
  have hreg : B.regions g' = (r.c.R - 8#64, 2808) :: (r.c.sa, 272) ::
      (addrOf spill1Label, 16) :: [(r.c.pgt + BitVec.ofNat 64 (8 * j), 8)] := by
    simp [Cut.regions, hrs, rsFS, hg.base, hg.sa, hg.lk, h60]
  have hmT : (r.c.pgt, 8 * r.c.n) ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg hc r.c.gh
      sc.mem.g := by simp [segRegions]
  have hnwT : NoWrap r.c.pgt (8 * r.c.n) := H.disj.1 _ hmT
  have ej : (r.c.pgt + BitVec.ofNat 64 (8 * j)).toNat = r.c.pgt.toNat + 8 * j := by
    unfold NoWrap at hnwT
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  intro q hq b n hb
  rw [hreg] at hb
  have hq4 : q < 4 := (List.getElem?_eq_some_iff.mp hb).1
  obtain rfl : q = 3 := by omega
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi ↦ ?_, ?_, fun q2 b2 n2 hne hb2 hro2 ↦ ?_, fun _ i hi ↦ ?_,
    fun h ↦ by rw [hborn] at h; cases h⟩
  · have := H.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (8 * j + i) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  · unfold NoWrap at hnwT ⊢; rw [ej]; omega
  · rw [hro] at hro2
    rw [hreg] at hb2
    have hq2 : q2 < 4 := (List.getElem?_eq_some_iff.mp hb2).1
    interval_cases q2 <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · have hap := F.seg _ hmT
      have hnwF : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := F.noWrap
      unfold Apart frameReg frameRegBytes at hap
      unfold Apart
      dsimp only at hap
      rw [ej]; omega
    · have hap : Apart r.c.sa segBytes r.c.pgt (8 * r.c.n) :=
        (List.pairwise_cons.mp H.disj.2).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
      unfold Apart segBytes at hap
      unfold Apart
      rw [ej]; omega
    · simp at hro2
    · exact absurd rfl hne
  · have := out_pgt (r := r) P (8 * j + i) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- RSP at a leaf whose RSP is the frame's `8`: `R`. -/
theorem leaf_rsp {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : rspOf st'.data = r.c.R := by
  show st'.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [(base_fs (k := k) hrs).1, hA.p.1.base]
  exact BitVec.sub_add_cancel _ _

/-- A leaf at the bounds panic, on to the goal. -/
theorem stop_goal (H : r.Hyp k) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rsFS ++ more)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k A Q g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9665)) (hrsp : S.reg .rsp = some (.ptr 0 8)) :
    Eventually (step1 Host.exe) (r.Goal k) st' :=
  (stop H.placed hA hrs hA.p.1.base hm hpc hrsp).bind fun _ h ↦ .done _ (.inr h)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
