module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverAsm.Model.Segments.PassSteps
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.StopSpecs
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Own
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.WordMove

/-!
# `segments::run`'s dispatch's preparation (x86-64): from `Ready` to the pages' pointers' copy

The facts of the cuts `1880` to `1942` beside `Mid`, and the steps between them:

- `ready_next`: from `Ready` (`1873`) to `cOwn` (`own_step`);
- `own_next`: `par_lo` stored; without pages to `cVec`, else `__rust_alloc(8 pages, 8)` to `cPages`;
- `pages_next`: a null block stops the run; else `memcpy` of the pages' pointers to `cCopied`;
- `copied_next`: to `cVec`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (ownFrame own32)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-! ## The cuts' facts -/

/-- At `cOwn`: `Prediction::own`'s result in the ghosts `50`, `51`. -/
def POwn [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ', Mid c r [] σ' g m ∧ TabKept c r m.dmem ∧ OwnG r.ow (g 50) (g 51)

/-- `par_lo` in the ghosts `59`, `60`. -/
def ParOk (r : Fx) (g : Nat → BitVec 64) : Prop := ParG (parLo32 r.ow) (g 59) (g 60)

/-- At `cPages`: the block for the pages' pointers at ghost `54`, or null. -/
def PPages [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ' nb, Mid c r nb σ' g m ∧ TabKept c r m.dmem ∧ 0 < r.pages ∧ ParOk r g ∧
    ((g 54 = 0 ∧ nb = [] ∧ Host.refuses) ∨ (g 54 ≠ 0 ∧ nb = [(g 54, 8 * r.pages)]))

/-- At `cCopied`: the pages' pointers copied to ghost `54`. -/
def PCopied [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ', Mid c r [(g 54, 8 * r.pages)] σ' g m ∧ TabKept c r m.dmem ∧ 0 < r.pages ∧
    ParOk r g ∧ CopyAt r (g 54) m.dmem

/-- At `cVec`: the pages' pointers at ghost `57`. -/
def PVec [Host] (c : Ctx) (r : Fx) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  ∃ σ', Mid c r (pagesBlk r.pages (g 57)) σ' g m ∧ TabKept c r m.dmem ∧ ParOk r g ∧
    CopyAt r (g 57) m.dmem

/-- **What part (b) fixes at `Ready`**, from its memory `d`, the `Mem`'s headers `hm`, `IN_TASK`'s
address `it` and the bounds' pointer `bp`. -/
def fxOf (σ : RtState) (d : DataMem) (lv : List Region) (tb : Option GPowHdr) (it bp : BitVec 64)
    (hm : MemHdrs) (yp : WalkState GPow) (p : Prediction Arg) (n threads : Nat) : Fx where
  σ := σ
  d := d
  lv := lv
  tb := tb
  it := it
  bp := bp
  pt := hm.pt.ptr
  pages := yp.1.pages
  segs := segmentCount n threads
  ow := own32 p ((Pass.bs n threads).getD 0 0)
    ((Pass.bs n threads).getD (segmentCount n threads) 0)
  gh := hm.gh
  t := yp.1.g

end

public section

/-- A word of 8 bytes is its two halves of 4. -/
theorem wordOf_8 (d : DataMem) (a : BitVec 64) :
    wordOf d a 8 = wordOf d a 4 + 2 ^ 32 * wordOf d (a + 4#64) 4 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, BitVec.add_assoc]
  simp only [show (4#64 : BitVec 64) + BitVec.ofNat 64 0 = BitVec.ofNat 64 4 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 1 = BitVec.ofNat 64 5 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 2 = BitVec.ofNat 64 6 from rfl,
    show (4#64 : BitVec 64) + BitVec.ofNat 64 3 = BitVec.ofNat 64 7 from rfl]
  omega

/-- Two 4-byte words, `u` at `a` and `v` at `a + 4`, are the 8-byte word `u + 2³² v`. -/
theorem word_pair {d : DataMem} {a : BitVec 64} {u v : Nat} (hu : WordAt d a 4 u)
    (hv : WordAt d (a + 4#64) 4 v) : wordOf d a 8 = u + 2 ^ 32 * v := by
  rw [wordOf_8, hu.2, hv.2]

/-! ## Values -/

section
variable [Host] {E : Env}

/-- `8 pages`. -/
theorem pageSize_eval {n : Nat} (h : E.vars 55 = BitVec.ofNat 64 n) :
    pageSize.eval E = BitVec.ofNat 64 (8 * n) := by
  show BinOp.apply .mul .W64 (E.vars 55) (BitVec.ofNat 64 8) = _
  rw [h, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]

/-- The test of a count against `0`. -/
theorem count_zero {x n : Nat} (h : E.vars x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {b : Bool}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.var x) (.var x)) (.lit 0)).eval E = b) :
    n = 0 ↔ b = true := by
  rw [← Merge.cond_nz hc, h]
  refine ⟨fun e ↦ by rw [e], fun e ↦ ?_⟩
  have e' := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at e'
  exact e'

end

/-- A word of the executor's memory, as a number. -/
theorem word_toNat {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    (word d a).toNat = wordOf d a 8 :=
  (ProverX64V3Clmul.Hints.wordAt_of_kword (d := d) (a := a) (v := word d a) fun j hj ↦ by
    have hj' : j < 8 := by simpa using hj
    rw [List.getElem_map, List.getElem_range]
    exact NativeRustcX64.Sym.get?_of_word h hj').2.symm

variable [Host] {c : Ctx} {r : Fx} {yp : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}

/-! ## From `Ready` -/

/-- **`Ready`'s facts for part (b)** (`FxOk`), the `Mem` in its headers `hm`, its blocks among
`bl`. -/
theorem fxOk_ready {s t : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hR : Ready c s t yp p n es' bl own σ tb st)
    {it : BitVec 64} (hit : it = c.σ0.tls 0 + addrOf ProverAsm.Runtime.inTaskDtpoffLabel) (bp : BitVec 64)
    {hm : MemHdrs} (hO : ObjsIn c st.data.dmem hm yp (c.es0 ++ es') bl) :
    FxOk c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp (c.es0 ++ es') bl := by
  have hF : MemFullAt st.data.dmem c.ma hm yp.1 := by
    obtain ⟨_, _, _, _, _, _, h, -⟩ := hO
    exact h
  have hbl : ∀ b ∈ hm.blocks yp.1, b ∈ bl := fun b hb ↦ by
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, e, -⟩ := hO
    rw [e]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl hb)))
  exact {
    sofar := hR.base.sofar
    pre := hR.pre
    env := hR.env.1
    disj := hR.ownApart
    segs2 := by
      obtain ⟨v, hv, -⟩ := hR.pass
      exact (ProverAsm.Model.Segments.prep_segs hv.prep).1
    segsLt := by
      obtain ⟨v, hv, -⟩ := hR.pass
      exact ProverAsm.Model.Segments.prep_segs_lt (ProverAsm.Model.Execute.arms ProverAsm.Model.Hints.GPow) hv.prep
    pt := fun h0 ↦ by
      have h0' : yp.1.pages ≠ 0 := h0
      have hle : yp.1.pages ≤ hm.pt.cap.toNat := hF.mem.pages.le
      have hcap : hm.pt.cap ≠ 0 := fun e ↦ by
        rw [e] at hle
        exact h0' (Nat.le_zero.mp hle)
      refine ⟨hm.pt.cap.toNat, List.mem_append_left _ (hbl _ ?_), hle⟩
      have hb : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ hm.pt.block 8 := by
        unfold ProverAsm.Statement.TranscriptTier.VecHdr.block
        rw [ite_eq_right hcap]
        exact List.mem_singleton_self _
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ hb))))
    pagesLt := by
      have hle : yp.1.pages ≤ hm.pt.cap.toNat := hF.mem.pages.le
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hle) hF.ptCap
    table := hF.gpow
    tableLv := fun b hb ↦ List.mem_append_left _ (hbl b (List.mem_append_right _ hb))
    objs := ⟨hm, rfl, rfl, rfl, rfl, hO⟩
    blLv := List.sublist_append_left _ _
    itEq := hit }

/-- **From `Ready` to `cOwn`** (`own_step`), with the invariant and `Prediction::own`'s four `u32`,
or the run stops. -/
theorem ready_next (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hown : OwnSpecA c.rt (c.S + WalkMem.walkFrame - ownFrame)) {s t : WalkState GPow}
    {p : Prediction Arg} {n : Nat} {es' : List ProverAsm.Model.Trace.Emit} {own : List Region}
    {σ : RtState} {tb : Option GPowHdr} {st : MachineState}
    (hR : Ready c s t yp p n es' bl own σ tb st) {it bp : BitVec 64}
    (hs : HeadSlots c it st.data.dmem) (h112 : WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat)
    {hm : MemHdrs} (hF : MemFullAt st.data.dmem c.ma hm yp.1) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ g, At2 c.k c.m0 Serial.frameSize (Out c) NoH cOwn
        (POwn c (fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads)) g st' c.rel) st := by
  set r : Fx := fxOf σ st.data.dmem (bl ++ own) tb it bp hm yp p n c.threads
  have hlast : ∀ x : BitVec 64, BinOp.apply .add .W64 x (BinOp.apply .mul .W64
      (BitVec.ofNat 64 (segmentCount n c.threads)) (BitVec.ofNat 64 8)) =
      x + BitVec.ofNat 64 (8 * segmentCount n c.threads) := fun x ↦ by
    rw [ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]
  have e55 : BitVec.ofNat 64 (wordOf st.data.dmem (c.ma + BitVec.ofNat 64 16) 8) =
      BitVec.ofNat 64 yp.1.pages := congrArg _ hF.mem.pages.len.2
  have e56 : BitVec.ofNat 64 (wordOf st.data.dmem (c.ma + BitVec.ofNat 64 8) 8) = hm.pt.ptr :=
    (congrArg _ hF.mem.pages.hdr.2.2).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  -- the template, with the shared ghosts and `&bounds[segs]` at `49`
  obtain ⟨g, hA⟩ := at2_ready (P := fun g _ ↦ PG c r g ∧
      g 49 = bp + BitVec.ofNat 64 (8 * segmentCount n c.threads)) hL hR fun it' bp' hs' h112' _ ↦ by
    have eit : it' = it := BitVec.eq_of_toNat_eq (hs'.inTask.2.symm.trans hs.inTask.2)
    have ebp : bp' = bp := BitVec.eq_of_toNat_eq (h112'.2.symm.trans h112.2)
    rw [eit, ebp]
    refine ⟨⟨baseG_baseGhosts c it _, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [baseGhosts_own (j := 45) (by decide)]; simp [prepOwn]
    · rw [baseGhosts_own (j := 46) (by decide)]
      show _ = BitVec.ofNat 64 (segmentCount n c.threads)
      simp [prepOwn]
    · rw [baseGhosts_own (j := 47) (by decide)]
      show _ = bp
      simp [prepOwn]
    · rw [baseGhosts_own (j := 48) (by decide)]
      show _ = BitVec.ofNat 64 (segmentCount n c.threads + 1)
      simp [prepOwn]
    · rw [baseGhosts_own (j := 55) (by decide)]
      refine Eq.trans ?_ e55
      simp [prepOwn]
    · rw [baseGhosts_own (j := 56) (by decide)]
      refine Eq.trans ?_ e56
      simp [prepOwn]
    · rw [baseGhosts_own (j := 49) (by decide), ← hlast]
      simp [prepOwn]
  obtain ⟨hPG, h49⟩ := hA.p
  have hso := hR.base.sofar
  have hM : Mid c r [] σ g st.data :=
    ⟨hPG, hR.base.df, Go.refl c σ st.data.dmem, hso, hR.ownApart, fun b hb ↦ by cases hb⟩
  have hRg : cReady.regions g = baseRegions c ++ [(g 45, 8), (g 47, 8), (g 49, 8)] :=
    hPG.base.regions 1873 [(.rbx, .var 47)] (pw ++ []) [(45, 8), (47, 8), (49, 8)]
      [(.var 47, 14, 0), (lastAt, 15, 0)] (13 :: [14, 15]) [] [] 1880 [(gotLabel "memcpy", 13)] [] []
  have h0 : (cReady.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hRg]; rfl
  refine At2.walkB hp hA wReady ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  have hl := leaf_of hA h0 hso hm1 prep_within.1 lim_ret.1
  have hrsp1 := leaf_rsp h0 hm1 wReady_callRegs.1
  have hM1 : Mid c r [] σ g st1.data := hM.leaf hl hm1.df lim_ret.2 hPG
  refine (own_step hL hown hR hPG.base hPG.got hPG.bp h49 h112 hA hm1
    (hm1.sameOutside_within hA.wf prep_within.1) hpc (P' := POwn c r)
    fun st2 σ' hrt hlive hso2 hwords hdf2 ↦ ?_).mono fun st' h ↦ h.symm.imp id fun h ↦ ⟨_, h⟩
  have hstk : ∀ q, InRange (c.R + 1024#64) 16 q → scratchRet c.m0 (c.S + segRunFrame) q :=
    fun q hq ↦ hso.frame_stack (frame_win_in (o := 1024) (n := 16) (by omega) hq)
  have hgift : ∀ q, σ'.own q → σ.own q ∨ (st1.data.dmem.get? q).isNone := fun q hq ↦
    (hrt.2.2.2.2.1 q hq).elim .inl fun h ↦ h.elim .inr fun hG ↦
      absurd hq (hso2.rtPre.2.2.2.1 q (hstk q hG))
  have hgo : Go c σ st.data.dmem σ' st2.data.dmem :=
    hM1.go.call hM1.sofar rfl hrsp1 hrt (fun q hq hs ↦ absurd (hstk q hq) hs.2)
      (fun o ho ↦ keep_off hL ho (a := 1024) (n := 16) (by decide)
        (by unfold KeepO at ho; omega))
      hgift (fun x hx ↦ (hlive x).2 hx) (fun x hx hn ↦ absurd ((hlive x).1 hx) hn)
  set E := cReady.envAt c.k g st.data
  have hb0 : E.base 0 = c.R - 8#64 := Env.base_eq (n := 2456) h0
  have hPG' : PG c r (gC [] [] [(0, 1032, 50), (0, 1040, 51)] E st2.data) :=
    hPG.of_eq fun j hj ↦ gC_own (fun _ ↦ rfl) (by omega) (by omega)
  have hT : TabKept c r st2.data.dmem :=
    ((show TabKept c r st.data.dmem from fun _ _ ↦ rfl).leaf hL hso hl).call hL hM1.sofar hrsp1 hrt
      fun p ht hG ↦ win_not_tab hL hM1.sofar (a := 1024) (n := 16) (by decide) hG ht
  refine ⟨σ', ⟨hPG', hdf2, hgo, hso2, hR.ownApart, fun b hb ↦ by cases hb⟩, hT, ?_, ?_,
    fun i hi ↦ ?_⟩
  · -- the frames' range
    have w0 : WordAt st2.data.dmem (c.R + 1024#64) 4 (r.ow.getD 0 0) := by
      have := hwords 0 (by decide)
      rw [show c.R + 1024#64 + BitVec.ofNat 64 (4 * 0) = c.R + 1024#64 from BitVec.add_zero _]
        at this
      exact this
    have w1 : WordAt st2.data.dmem (c.R + 1024#64 + 4#64) 4 (r.ow.getD 1 0) :=
      hwords 1 (by decide)
    have hmp : Mapped st2.data.dmem (c.R + 1024#64) 8 := fun j hj ↦
      hso2.stack_mapped (hstk _ (inRange_off0 (by omega)))
    show (word st2.data.dmem (E.base 0 + BitVec.ofNat 64 1032)).toNat = _
    have f1 : c.R - 8#64 + BitVec.ofNat 64 1032 = c.R + 1024#64 := Merge.frame_add c 1024
    rw [hb0, f1, word_toNat hmp]
    exact word_pair w0 w1
  · -- the heaps' range
    have f1 : c.R - 8#64 + BitVec.ofNat 64 1040 = c.R + 1024#64 + 8#64 :=
      (Merge.frame_add c 1032).trans (BitVec.add_assoc c.R 1024#64 8#64).symm
    have w0 : WordAt st2.data.dmem (c.R + 1024#64 + 8#64) 4 (r.ow.getD 2 0) :=
      hwords 2 (by decide)
    have w1 : WordAt st2.data.dmem (c.R + 1024#64 + 8#64 + 4#64) 4 (r.ow.getD 3 0) := by
      rw [BitVec.add_assoc (c.R + 1024#64) 8#64 4#64]
      exact hwords 3 (by decide)
    have hmp : Mapped st2.data.dmem (c.R + 1024#64 + 8#64) 8 := fun j hj ↦
      hso2.stack_mapped (hstk _ (ProverX64V3Clmul.Hints.inRange_off (o := 8) (by omega)))
    show (word st2.data.dmem (E.base 0 + BitVec.ofNat 64 1040)).toNat = _
    rw [hb0, f1, word_toNat hmp]
    exact word_pair w0 w1
  · have h := (hwords i hi).lt_pow
    have hlen : i < (own32 p ((Pass.bs n c.threads).getD 0 0)
        ((Pass.bs n c.threads).getD (segmentCount n c.threads) 0)).length := by
      simp [own32]; omega
    show (own32 p _ _).getD i 0 < 2 ^ 32
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact lt_of_lt_of_eq h (by norm_num)

/-! ## `1880`: `par_lo`, the block for the pages' pointers -/

/-- **From `cOwn`**: to `cVec` without pages, to `cPages` after `__rust_alloc(8 pages, 8)`, or a
stop. -/
theorem own_next (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame)) (hr : FxOk c r yp es bl)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cOwn (POwn c r) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      (∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cPages (PPages c r) g' st' c.rel) ∨
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cVec (PVec c r) g' st' c.rel) st := by
  obtain ⟨σ', hM, hT, hO⟩ := hA.p
  obtain ⟨e0, c0, k1, v1, s1, e2, c2, k3, v3, s3⟩ := ok_Own
  obtain ⟨-, ⟨wo0, wo1, wo2, wo3⟩, -⟩ := prep_within
  obtain ⟨⟨rd1, rs1⟩, rd3, rs3⟩ := wOwn_callRegs
  set E := cOwn.envAt c.k g st.data
  have h55 : E.vars 55 = BitVec.ofNat 64 r.pages := hM.ghosts.pages
  have h8 : 8 * r.pages < 2 ^ 64 := Nat.lt_trans hr.pagesLt (by norm_num)
  have hpg : r.pages < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide)) h8
  have hO' : OwnG r.ow (E.vars 50) (E.vars 51) := hO
  have hsize : (pageSize.eval E).toNat = 8 * r.pages := by
    rw [pageSize_eval h55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8]
  -- without pages: no block, nothing to copy
  have empt : r.pages = 0 → ∀ {g' : Nat → BitVec 64} {m : MachineData}, Mid c r [] σ' g' m →
      TabKept c r m.dmem → ParOk r g' → PVec c r g' m := fun h0 {g' m} hM' hT' hpar ↦ by
    refine ⟨σ', ?_, hT', hpar, fun i hi ↦ absurd hi (by omega)⟩
    rw [show pagesBlk r.pages (g' 57) = [] from ite_eq_left h0]
    exact hM'
  refine At2.walkB hp hA wOwn ⟨trivial, rfl, trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hz : r.pages = 0 := (count_zero h55 hpg hc.1).mpr rfl
    exact .done _ (.inr (.inr ⟨_, pc_next hL (A := cOwn) (B := cVec) rfl rfl hA hM hm wo0 lim_par.1
      lim_par.2 hpc (σ := σOwn0) (by decide) e0 c0 (P' := PVec c r)
      fun hM1 hl ↦ empt hz hM1 (hT.leaf hL hM.sofar hl) (parG_none hO' hc.2.1)⟩))
  · have hz : r.pages ≠ 0 := fun h ↦ absurd ((count_zero h55 hpg hc.1).mp h) (by decide)
    refine (alloc_next hL hRA hr (A := cOwn) (B := cPages) rfl rfl hA hM hm s1 wo1 lim_par rfl hpc
      (n := 8 * r.pages) (by omega) ((congrArg BitVec.toNat (hm.regs .rdi _ rd1)).trans hsize)
      (hm.regs .rsi _ rs1) (σ := σOwn1) (x := 54) (by decide) (by decide) k1 v1
      (P' := PPages c r) fun st2 σ2 nb2 hl hrsp1 hM1 hpost hM2 hcase ↦ ?_).mono
        fun _ h ↦ h.symm.imp id .inl
    rw [List.append_nil] at hM2
    exact ⟨σ2, nb2, hM2, (hT.leaf hL hM.sofar hl).call hL hM1.sofar hrsp1 hpost fun _ _ h ↦ h,
      Nat.pos_of_ne_zero hz, parG_none hO' hc.2.1, hcase⟩
  · have hz : r.pages = 0 := (count_zero h55 hpg hc.1).mpr rfl
    exact .done _ (.inr (.inr ⟨_, pc_next hL (A := cOwn) (B := cVec) rfl rfl hA hM hm wo2 lim_par.1
      lim_par.2 hpc (σ := σOwn2) (by decide) e2 c2 (P' := PVec c r)
      fun hM1 hl ↦ empt hz hM1 (hT.leaf hL hM.sofar hl) (parG_some hO' hc.2.1)⟩))
  · have hz : r.pages ≠ 0 := fun h ↦ absurd ((count_zero h55 hpg hc.1).mp h) (by decide)
    refine (alloc_next hL hRA hr (A := cOwn) (B := cPages) rfl rfl hA hM hm s3 wo3 lim_par rfl hpc
      (n := 8 * r.pages) (by omega) ((congrArg BitVec.toNat (hm.regs .rdi _ rd3)).trans hsize)
      (hm.regs .rsi _ rs3) (σ := σOwn3) (x := 54) (by decide) (by decide) k3 v3
      (P' := PPages c r) fun st2 σ2 nb2 hl hrsp1 hM1 hpost hM2 hcase ↦ ?_).mono
        fun _ h ↦ h.symm.imp id .inl
    rw [List.append_nil] at hM2
    exact ⟨σ2, nb2, hM2, (hT.leaf hL hM.sofar hl).call hL hM1.sofar hrsp1 hpost fun _ _ h ↦ h,
      Nat.pos_of_ne_zero hz, parG_some hO' hc.2.1, hcase⟩

/-! ## `1932`: the pages' pointers copied -/

/-- **From `cPages`**: a null block stops the run; else `memcpy(copy, [Mem + 8], 8 pages)` returns
to `cCopied`. -/
theorem pages_next (hp : PlacedBut 2006 code c.k) (hL : Layout c)
    (hcpy : MemcpySpec c.rt (c.S + WalkMem.walkFrame)) (hr : FxOk c r yp es bl)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cPages (PPages c r) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cCopied (PCopied c r) g' st' c.rel) st := by
  obtain ⟨σ', nb, hM, hT, hpos, hpar, hcase⟩ := hA.p
  obtain ⟨-, rs0, k1, v1, s1⟩ := ok_Pages
  obtain ⟨-, -, wP, -⟩ := prep_within
  obtain ⟨rd, rs, rx⟩ := wPages_callRegs
  set E := cPages.envAt c.k g st.data
  have h55 : E.vars 55 = BitVec.ofNat 64 r.pages := hM.ghosts.pages
  have h8 : 8 * r.pages < 2 ^ 64 := Nat.lt_trans hr.pagesLt (by norm_num)
  have hsize : (pageSize.eval E).toNat = 8 * r.pages := by
    rw [pageSize_eval h55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8]
  refine At2.walkB hp hA wPages ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `5076`: the block is null, `handle_error`
    obtain ⟨lf, l, ri, hw, hs, hl, h1⟩ := wStop5076_ok
    exact (Merge.stop_leaf_frame hp hA (pc_sc _ _ _ _) hM.sofar hm rs0 hw hs ⟨hl, _, h1, .inl rfl⟩
      (fun h ↦ absurd (h1.symm.trans h) (by simp)) hpc
      (hcase.resolve_right fun h ↦ h.1 ((Merge.cond_nz hc.1).mpr rfl)).2.2).mono
      fun _ h ↦ .inl h
  · -- the copy
    have hnz : g 54 ≠ 0 := fun h ↦ absurd ((Merge.cond_nz hc.1).mp h) (by decide)
    obtain rfl : nb = [(g 54, 8 * r.pages)] := hcase.elim (fun h ↦ absurd h.1 hnz) fun h ↦ h.2
    have hx : (g 54, 8 * r.pages) ∈ [(g 54, 8 * r.pages)] ++ r.lv :=
      List.mem_append_left _ (List.mem_singleton_self _)
    have hxl := hM.live hx
    have hso := hM.sofar
    obtain ⟨-, hnd, -, -, -, -⟩ := hso.apart.2.2 _ hxl
    obtain ⟨cap, hpt, hle⟩ := hr.pt (by omega)
    obtain ⟨hmS, hnS, -, -, -, -⟩ := hso.apart.2.2 _ (hM.live (List.mem_append_right _ hpt))
    have hfr : Apart (c.R - 8#64) 2456 (g 54) (8 * r.pages) := frame_apart_live hso hxl
    have hap0 : Apart (g 54) (8 * r.pages) r.pt (8 * cap) :=
      hM.apart (List.mem_singleton_self _) hpt
    refine (copy_next hL hcpy hr (A := cPages) (B := cCopied) rfl rfl hA hM hm s1 wP hpc
      (dst := g 54) (src := r.pt) (n := 8 * r.pages) (hm.regs .rdi _ rd)
      ((hm.regs .rsi _ rs).trans hM.ghosts.pt)
      ((congrArg BitVec.toNat (hm.regs .rdx _ rx)).trans hsize) (fun j hj ↦ hmS j ?_) hnd ?_ ?_ ?_
      (fun q hq ↦ .inr ⟨_, List.mem_append_right _ hx, hq⟩)
      (fun hrsp1 q hq hs ↦ (Merge.live_off hso hxl hq).2
        (calleeRet_stack hrsp1 (scratchRet_of_scratch hs)))
      (fun q hq hs ↦ absurd hs (hM.go.new_unsafe hxl (hM.new _ (List.mem_singleton_self _)) hq))
      (fun o ho hin ↦ notInRange_of_apart hfr (hL.noWrap _ List.mem_cons_self) hnd
        (frame_in o (by unfold KeepO at ho; omega)) hin)
      k1 v1 (Gx := InRange (g 54) (8 * r.pages)) (fun _ h ↦ .inr h)
      (fun _ h ↦ hM.block_out hL hx h) (fun i b k hi ↦ hM.block_off hL hx i b k hi)
      (P' := PCopied c r) fun st2 hl hrsp1 hM1 hpost hcp hM2 ↦ ?_).mono fun _ h ↦ h.symm
    · show j < 8 * cap
      omega
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hle) _) hnS
    · unfold Apart at hap0 ⊢
      omega
    · unfold Apart at hfr ⊢
      omega
    · refine ⟨σ', hM2, (hT.leaf hL hso hl).call hL hM1.sofar hrsp1 hpost fun p ht hG ↦
        live_not_tab hL hso hxl hG ht, hpos, hpar, fun i hi v hv ↦ hv.move fun j hj ↦ ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (hcp _ (by omega)).trans ?_
      exact hM1.go.live_eq hL hr.sofar (hr.sofar.live_of_lv hpt)
        (inRange_off0 (show 8 * i + j < 8 * cap by omega))

/-! ## `1939`: to the pages' `Vec` -/

/-- **From `cCopied` to `cVec`.** -/
theorem copied_next (hp : PlacedBut 2006 code c.k) (hL : Layout c) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCopied (PCopied c r) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 c.k c.m0 Serial.frameSize (Out c) NoH cVec (PVec c r) g' st' c.rel) st := by
  obtain ⟨σ', hM, hT, hpos, hpar, hcp⟩ := hA.p
  obtain ⟨-, -, -, wC, -⟩ := prep_within
  have e : pagesBlk r.pages (g 54) = [(g 54, 8 * r.pages)] := ite_eq_right (by omega)
  refine At2.walkB hp hA wCopied ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    pc_next hL (A := cCopied) (B := cVec) rfl rfl hA hM hm wC lim_nil.1 lim_nil.2 hpc
      (σ := σCopied0) (by decide) ok_Copied.1 ok_Copied.2 (P' := PVec c r) fun hM1 hl ↦
      ⟨σ', ?_, hT.leaf hL hM.sofar hl, hpar, ?_⟩⟩, trivial⟩
  · show Mid c r (pagesBlk r.pages (g 54)) σ' _ _
    rw [e]
    exact hM1
  · show CopyAt r (g 54) st1.data.dmem
    refine hcp.keep fun p hq ↦ ?_
    rw [e] at hq
    obtain ⟨x, hx, hin⟩ := hq
    exact hl.live_eq hM.sofar (hM.live (List.mem_append_left _ hx)) hin

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
