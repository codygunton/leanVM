module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Plan
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Model
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Bump
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Own
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Write
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `read`: from the entry to the copy's end

From the read's entry `E` (`RowKit`'s `qE` of the cell `a`): `ensure`, the own test, then the cell
copied to `p`'s lanes (RBX, `112(%rsp)`, `24(%rsp)`), `used` and the abandoned flag written, to
`R0` (5304), the machine the copy's (`copyM`):

- an own cell below the pages' count: the kit's `entry_page_u`, `page_cell`, then `copy_own`;
- any other: the kit's `entry_over_u` (`Segment::over`), then `copy_over`;
- a page past the pages' count: the bounds panic (9665), a stop entry.

`to_R0` composes them. The evaluations of the code's values (`T`, `hiS`, `offS`, `usedT`) come
first.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Read

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC PageIdx CellOff rs0 σPageOf σCellOf)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (env_gh loads leaf_same leaf_seg base_gh
  regions_gh stop_at)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat ult64 eq64 add1_64
  load_of lanes_cell)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.RC (gOf_keep)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump (s1 x0 sO)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The code's values -/

section eval

variable [Kraken.Labels] {env : Env} {a : Nat}

/-- `a`'s `u32` (`movl %r12d, %r14d`). -/
theorem T_eval (h30 : env.vars 30 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    T.eval env = BitVec.ofNat 64 a :=
  RowKit.acByte_eval h30 ha

/-- `T`'s low 32 bits. -/
theorem T_low (h30 : env.vars 30 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    NativeRustcX64.Sym.low .W32 (T.eval env) = BitVec.ofNat 32 a := by
  rw [T_eval h30 ha]
  exact low32_ofNat a

/-- ghost 30's low 32 bits. -/
theorem v30_low (h30 : env.vars 30 = BitVec.ofNat 64 a) :
    NativeRustcX64.Sym.low .W32 ((Sym.var 30).eval env) = BitVec.ofNat 32 a := by
  show NativeRustcX64.Sym.low .W32 (env.vars 30) = _
  rw [h30]
  exact low32_ofNat a

theorem hiS_ok : PageIdx hiS := fun env c hc h30 ↦ by
  simp only [hiS, T, Sym.eval, h30, RowKit.trunc32 hc]
  exact Arith.Reads.shr16 hc

theorem offS_ok : CellOff offS := fun env c h30 ↦ by
  have e : (Sym.un (.zext .W16) .W32 T).eval env = BitVec.ofNat 64 (c % 65536) := by
    simp only [T, Sym.eval, h30]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [offS, Sym.eval, e]
  apply BitVec.eq_of_toNat_eq
  have hm : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  simp only [Sym.eval, BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    cellBytes, pageCells]
  norm_num
  omega

/-- `used = max(used, a + 1)`, as `cmova` forms it from `T + 1`. -/
theorem usedT_eval (h30 : env.vars 30 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) {u : Nat}
    (hu : (Sym.load 1 248 8).eval env = BitVec.ofNat 64 u) (hul : u < 2 ^ 64) :
    usedT.eval env = BitVec.ofNat 64 (max u (a + 1)) := by
  have h1 : T1.eval env = BitVec.ofNat 64 (a + 1) := by
    show BinOp.apply .add .W64 (T.eval env) (BitVec.ofNat 64 1) = _
    rw [T_eval h30 ha]
    exact add1_64 a
  have hu' : env.load 1 248 8 = BitVec.ofNat 64 u := hu
  have hac : a + 1 < 2 ^ 64 := by omega
  simp only [usedT, Sym.eval, SBool.eval, h1, hu', ult64 hac hul, eq64 hac hul]
  split
  · next hc =>
    simp at hc
    rw [Nat.max_eq_right (by omega)]
  · next hc =>
    simp at hc
    rw [Nat.max_eq_left (by omega)]

/-- The page test, `T >> 16 < n`. -/
theorem pageT_eval (h30 : env.vars 30 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) {n : Nat}
    (hn : (Sym.load 1 80 8).eval env = BitVec.ofNat 64 n) (hnl : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 30)) (.lit 16)) (.load 1 80 8)).eval
      env = decide (a / pageCells < n) :=
  Arith.Reads.page_eval (T_eval h30 ha) hn ha hnl

/-- **Two of a word's lanes are zero** (`movq`, `orq`, `je`). -/
theorem zero2_eval {v : LeanVM.Parameters.E} {x y : Sym} (hx : x.eval env = v.c2.lane.toBitVec)
    (hy : y.eval env = v.c1.lane.toBitVec) :
    (SBool.cmp .eq .W64 (.bin .or .W64 x y) (.lit 0)).eval env =
      decide (v.c2.lane.toBitVec = 0#64 ∧ v.c1.lane.toBitVec = 0#64) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, hx, hy]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine Bool.eq_iff_iff.2 ?_
  rw [beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have hb : ∀ i, (v.c2.lane.toBitVec ||| v.c1.lane.toBitVec).getLsbD i = false := fun i ↦ by
      rw [h]; simp
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
      have := hb i <;> simp only [BitVec.getLsbD_or, Bool.or_eq_false_iff] at this <;>
      simp [this]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    rfl

/-- `nbump`'s byte as the push stores it, from its spill. -/
theorem nbH_eval {b : Nat} (h37 : (Sym.var 37).eval env = BitVec.ofNat 64 b) (hb : b < 2 ^ 8) :
    nbH.eval env = BitVec.ofNat 64 b := by
  have hB : nbB.eval env = BitVec.ofNat 64 b := RowKit.nbByte_eval h37 hb
  have hby : Sym.bytesOf (BitVec.ofNat 64 b) 0 1 = BitVec.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.bytesOf, BitVec.toNat_ofNat]
    omega
  show UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32
    (UnOp.apply (.bytes 0 1) .W64 (nbB.eval env))) = _
  rw [hB]
  show UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (Sym.bytesOf (BitVec.ofNat 64 b) 0 1)) = _
  rw [hby]
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.zeroExtend_eq_setWidth]
  omega

end eval

/-! ## A frame word a leaf does not write -/

variable [Host] {k : Nat} {r : RC} {a o3 : Nat}

/-- **A word off a leaf's writes**, kept. -/
theorem keep_w [Kraken.Labels] {A : Cut2} {g : Nat → BitVec 64} {dm : MachineData} {d' : DataMem}
    (hwf : (A.envAt k g dm).WFRo) {lim : List (Nat × Nat × Nat)}
    (hsame : SameOutside dm.dmem d' (InLim (A.envAt k g dm) lim)) {q : Nat} {b : BitVec 64}
    {nA : Nat} (hq : (A.regions g)[q]? = some (b, nA)) {o n v : Nat} (hn : o + n ≤ nA)
    (hav : avoid A.toCut q o (o + n) lim = true) (hw : WordAt dm.dmem (b + BitVec.ofNat 64 o) n v) :
    WordAt d' (b + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame _ (not_inLim hwf hq hn hav (by omega) (by omega))

/-! ## The facts at `R0` -/

/-- **At `R0`**: the cell `a` in ghost 30, `o3` in ghost 54, the own range's ends in ghosts 41
and 42, `p`'s lanes in 25, 26, 28; the machine on its segment as the copy's `copyM`. -/
def Q0 [Kraken.Labels] (r : RC) (a o3 : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 a ∧ g 54 = BitVec.ofNat 64 o3 ∧
    g 41 = BitVec.ofNat 64 r.s.seg.own.1.1 ∧ g 42 = BitVec.ofNat 64 r.s.seg.own.1.2 ∧
    LanesAt g (r.s.read a).1 ∧ r.SegQ (copyM r.s a) RowKit.anyE d

/-- The goal of the run to `R0`. -/
abbrev R0Goal (k : Nat) (r : RC) (a o3 : Nat) (st : MachineState) : Prop :=
  (∃ g, r.At k R0 (Q0 r a o3) g st) ∨ AtStop st

omit [Host] in
theorem copyM_used (s : SegMem GPow) (a : Nat) : (copyM s a).seg.used = max s.seg.used (a + 1) :=
  (copyM_fields s a).2.2.1

omit [Host] in
/-- The abandoned flag after the copy: or'ed with the cell's not being written. -/
theorem ab_ite {t : SegMem GPow} {x : Cell} :
    (if x.state ≠ .written then t.abandon else t).seg.abandoned =
      (t.seg.abandoned || decide (x.state ≠ .written)) := by
  by_cases h : x.state = .written <;> simp [h, SegMem.abandon]

omit [Host] in
/-- The machine before and after the copy: alike but for the scalars. -/
theorem sameBody_own {s : SegMem GPow} (h : s.own a = true) :
    SameBody (s1 s a).seg (copyM s a).seg := by
  rw [copyM_own h]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [Host] in
theorem sameBody_over {s : SegMem GPow} (h : s.own a = false) :
    SameBody (sO s a).seg (copyM s a).seg := by
  rw [copyM_over h]
  unfold ReadK.afterOver
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The copy -/

/-- **The copy's leaf keeps the machine on its segment**: from a cut whose region 3 (ghost `j`) is
the cell `x` read, the machine `sc`, a leaf that writes `used` (`u`), the abandoned flag (`abS`)
and frame words: the machine `sc'`, alike but for `used` and the abandoned flag. -/
theorem copy_seg (P : r.Pre) {A : Cut2} {j : Nat} (hrs : A.rs = rs0 ++ [(j, 32)])
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A Q g st) {σc : RtState}
    {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} (hS : r.Seg σc hc sc tbc st.data)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A R0 3 S limCopy = true) {u : Sym} (hw : CopyW u S) {x : Cell}
    (hx : CellAt st.data.dmem (g j) x) {sc' : SegMem GPow} (hb : SameBody sc.seg sc'.seg)
    (hmem : sc'.mem = sc.mem) (hcnt : sc'.seg.counts = sc.seg.counts)
    (hnb : sc'.seg.nbump = sc.seg.nbump)
    (hu : u.eval (A.envAt k g st.data) = BitVec.ofNat 64 sc'.seg.used) (hul : sc'.seg.used < 2 ^ 64)
    (hab : sc'.seg.abandoned = (sc.seg.abandoned || decide (x.state ≠ .written)))
    (hav1 : avoid A.toCut 1 256 260 limCopy = true) (hav2 : avoid A.toCut 1 260 264 limCopy = true)
    (hav3 : avoid A.toCut 1 265 266 limCopy = true) :
    r.Seg σc hc sc' tbc st'.data := by
  obtain ⟨hg, -⟩ := hA.p
  have H := hS.step.held
  have hF := (RowKit.RC.Seg.frameOk P hS).1
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  have h3 : (A.envAt k g st.data).regions[3]? = some (g j, 32) := by rw [hreg]; rfl
  have hq1 : (A.regions g)[1]? = some (r.c.sa, 272) := h1
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have sc0 := Scalars.of_full H.full
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  -- the flag's value
  have hab' : ((abS).eval (A.envAt k g st.data)) =
      BitVec.ofNat 64 (if sc'.seg.abandoned then 1 else 0) := by
    have e := Arith.Reads.abS_eval (env := A.envAt k g st.data) (q := 3)
      (ab := sc.seg.abandoned) (st := x.state) (load_of (Env.base_eq h1) sc0.abandoned)
      (load_of (Env.base_eq h3) hx.state)
    apply BitVec.eq_of_toNat_eq
    rw [show abS = Arith.Reads.abS 3 from rfl, e, hab]
    split <;> rfl
  have hsc : Scalars st'.data.dmem r.c.sa sc'.seg := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 248) (n := 8) (by decide) hw.1 hu
        (by show _ < 2 ^ 64; exact hul) (by decide)
    · rw [hb.parLo]
      exact keep_w hA.wf hso hq1 (o := 256) (n := 4) (by decide) hav1 sc0.parLo
    · rw [hcnt]
      exact keep_w hA.wf hso hq1 (o := 260) (n := 4) (by decide) hav2 sc0.counts
    · exact Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 264) (n := 1) (by decide) hw.2 hab'
        (by split <;> decide) (by decide)
    · rw [hnb]
      exact keep_w hA.wf hso hq1 (o := 265) (n := 1) (by decide) hav3 sc0.nbump
  have hag : ∀ p, Foot r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc p →
      ¬ scalarsAt r.c.sa p → st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hfoot hns
    refine hso p fun hin ↦ ?_
    obtain ⟨q, hq, b, sz, hbq, hlo, hhi⟩ := hin
    simp only [limCopy, List.mem_cons, List.not_mem_nil, or_false] at hq
    have e248 : (r.c.sa + 248#64).toNat = r.c.sa.toNat + 248 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by unfold NoWrap at hnwS; omega)
    have hnw248 : NoWrap (r.c.sa + 248#64) 18 := by
      unfold NoWrap at hnwS ⊢; rw [e248]; omega
    have hnwF : NoWrap (r.c.R - 8#64) 2808 := hF.noWrap
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only at hbq hlo hhi
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact hns ((inRange_toNat hnw248).2 ⟨by omega, by omega⟩)
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact hns ((inRange_toNat hnw248).2 ⟨by omega, by omega⟩)
    all_goals
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact foot_not_frame H hF hfoot ((inRange_toNat hnwF).2 ⟨by omega, by omega⟩)
  have H' := H.scalars hk hag hmem hb hsc
  exact leaf_seg P hrs hrsp hA hS hm hok (by decide)
    (fun _ ⟨q, hq, _⟩ ↦ by simp [limCopy] at hq) hb.own (by rw [hmem]) H'

/-- The register and frame values every cut keeps, across an edge whose `σ` keeps them. -/
theorem keep4 {σ : List (Nat × Sym)} {env : Env} (h41 : σ.lookup 41 = none)
    (h42 : σ.lookup 42 = none) (h43 : σ.lookup 43 = none) (h54 : σ.lookup 54 = none) :
    gOf σ env 41 = env.vars 41 ∧ gOf σ env 42 = env.vars 42 ∧ gOf σ env 43 = env.vars 43 ∧
      gOf σ env 54 = env.vars 54 :=
  ⟨gOf_keep h41, gOf_keep h42, gOf_keep h43, gOf_keep h54⟩

/-- **An own cell's copy** (`Co` to `R0`): `p`'s lanes the cell's, `used` the entry's leaf's
(ghost 43), the abandoned flag; the machine `copyM`. -/
theorem copy_own (B : r.BPre a) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k Co (r.qCell a) g st) (hm : Match (Co.envAt k g st.data) wCo.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + R0.i))
    (h41 : g 41 = BitVec.ofNat 64 r.s.seg.own.1.1) (h42 : g 42 = BitVec.ofNat 64 r.s.seg.own.1.2)
    (h43 : g 43 = BitVec.ofNat 64 (max r.s.seg.used (a + 1))) (h54 : g 54 = BitVec.ofNat 64 o3) :
    r.At k R0 (Q0 r a o3) (gOf σlanes (Co.envAt k g st.data)) st' := by
  have P := B.pre
  obtain ⟨hg, -, h30, hown, hpg, ⟨σc, hc, tbc, hS, -⟩, -, h22⟩ := hA.p
  obtain ⟨hok, hw⟩ := ok_Co_R0
  simp only [RowKit.EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  have hreg := regions_gh (k := k) (B := Co) (more := [(22, 32)]) rfl hg (d := st.data)
  have h3 : (Co.envAt k g st.data).regions[3]? = some (g 22, 32) := by rw [hreg]; rfl
  have hacn : a < pageCells * r.c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)] at hpg; rw [Nat.mul_comm]; exact hpg
  have hcell : CellAt st.data.dmem (g 22) ((s1 r.s a).mem.cells a) := by
    rw [h22]
    exact hS.step.held.cells a hacn (by simp only [segReads, Bool.or_eq_true]; exact .inl hown)
  have hul : (copyM r.s a).seg.used < 2 ^ 64 := by
    rw [copyM_used]
    have := (loads (k := k) (B := Co) (more := [(22, 32)]) rfl hg hS.step.held
      (d := st.data)).lt.2.2.2.2.2.1
    have := B.c_lt
    simp only [s1, SegMem.ensure] at *
    omega
  have hSeg : r.Seg σc hc (copyM r.s a) tbc st'.data :=
    copy_seg P (A := Co) rfl rsp_read.2.2.1 hA hS hm hok hw hcell (sameBody_own hown)
      (by rw [(copyM_fields r.s a).1]; rfl)
      (by rw [copyM_own hown]; split <;> rfl) (by rw [copyM_own hown]; split <;> rfl)
      (by show g 43 = _; rw [h43, copyM_used]) hul
      (by rw [copyM_own hown]; exact ab_ite)
      (by decide) (by decide) (by decide)
  obtain ⟨l0, l1, l2⟩ := lanes_cell (env := Co.envAt k g st.data) (Env.base_eq h3) hcell
  have hp : (r.s.read a).1 = ((s1 r.s a).mem.cells a).word := by
    rw [read_fst, slot_own hown]; rfl
  refine RowKit.RC.next hA hm hpc hok hcov hhi (by decide)
    (fresh2_none (by simp [R0, RowKit.entryOf, RowKit.mkCut, rs0]))
    (fun q hq ↦ by simp [R0, RowKit.entryOf, RowKit.mkCut] at hq) rfl
    ⟨(gOf_keep (by decide)).trans h30, (gOf_keep (by decide)).trans h54,
      (gOf_keep (by decide)).trans h41, (gOf_keep (by decide)).trans h42, ?_,
      σc, hc, tbc, hSeg, trivial⟩
  rw [hp]
  exact ⟨l0, l1, l2⟩

/-- **Any other cell's copy** (`O` to `R0`): `p`'s lanes the overlay cell's, `used` again, the
abandoned flag; the machine `copyM` (`afterOver`). -/
theorem copy_over (B : r.BPre a) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k O (r.qOver a) g st) (hm : Match (O.envAt k g st.data) wO.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + R0.i)) (h54 : g 54 = BitVec.ofNat 64 o3) :
    r.At k R0 (Q0 r a o3) (gOf σlanesO (O.envAt k g st.data)) st' := by
  have P := B.pre
  obtain ⟨hg, -, h30, hown, ⟨σc, hc, tbc, hS, -⟩, hcell⟩ := hA.p
  obtain ⟨hok, hw⟩ := ok_O_R0
  simp only [RowKit.EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  have hreg := regions_gh (k := k) (B := O) (more := [(23, 32)]) rfl hg (d := st.data)
  have h3 : (O.envAt k g st.data).regions[3]? = some (g 23, 32) := by rw [hreg]; rfl
  have L : SegLoads (O.envAt k g st.data) hc (sO r.s a) r.c.pgt r.c.n :=
    loads (more := [(23, 32)]) rfl hg hS.step.held
  have hacl := B.c_lt
  obtain ⟨hom, hoo, -, -, hou, -, hon, hoc⟩ := ReadK.over_fields (r.s.ensure a) a
  have hsu : (sO r.s a).seg.used = max r.s.seg.used (a + 1) := hou
  have hso : (sO r.s a).seg.own = r.s.seg.own := hoo
  have hafter : copyM r.s a =
      if (x0 r.s a).state ≠ .written then (sO r.s a).abandon else sO r.s a := by
    rw [copyM_over hown]; rfl
  have hul : max r.s.seg.used (a + 1) < 2 ^ 64 := by
    have := L.lt.2.2.2.2.2.1; rw [hsu] at this; exact this
  have hSeg : r.Seg σc hc (copyM r.s a) tbc st'.data :=
    copy_seg P (A := O) rfl rsp_read.2.2.2.1 hA hS hm hok hw hcell (sameBody_over hown)
      (by rw [(copyM_fields r.s a).1, sO, hom]; rfl)
      (by rw [hafter]; split <;> rfl) (by rw [hafter]; split <;> rfl)
      (by
        rw [usedT_eval h30 hacl L.used (by rw [hsu]; exact hul), copyM_used, hsu,
          Nat.max_eq_left (Nat.le_max_right _ _)])
      (by rw [copyM_used]; exact hul)
      (by rw [hafter]; exact ab_ite)
      (by decide) (by decide) (by decide)
  obtain ⟨l0, l1, l2⟩ := lanes_cell (env := O.envAt k g st.data) (Env.base_eq h3) hcell
  have hp : (r.s.read a).1 = (x0 r.s a).word := by
    rw [read_fst, slot_over hown]; rfl
  refine RowKit.RC.next hA hm hpc hok hcov hhi (by decide)
    (fresh2_none (by simp [R0, RowKit.entryOf, RowKit.mkCut, rs0]))
    (fun q hq ↦ by simp [R0, RowKit.entryOf, RowKit.mkCut] at hq) rfl
    ⟨(gOf_keep (by decide)).trans h30, (gOf_keep (by decide)).trans h54, ?_, ?_, ?_,
      σc, hc, tbc, hSeg, trivial⟩
  · show (Sym.load 1 224 4).eval _ = _
    rw [L.lo1, hso]
  · show (Sym.load 1 228 4).eval _ = _
    rw [L.hi1, hso]
  · rw [hp]
    exact ⟨l0, l1, l2⟩

/-! ## From the entry to `R0` -/

omit [Host] in
/-- `O` as the kit's constructor states it. -/
theorem O_eq : O = RowKit.overOf readDirty 5288 (keepR ++ [(.r14, T), (.rbx, T1), (.rax, .ptr 3 0)])
    keepW 0 := rfl

/-- A leaf at the bounds panic (9665): a stop entry. -/
theorem panic_at (hp : Placed code k) {A : Cut2} (hrs : A.rs = rs0 ++ [])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k A Q g st) {S : SState} (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 9665))
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st) :
    Eventually (step1 Host.exe) R st' := by
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨h0, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  obtain ⟨d', pc'⟩ := st'
  simp only at hpc hm
  subst hpc
  exact (stop_at hA h0 hm hrsp fun m h1 h2 ↦ Arith.stop898 hp h1 h2).mono fun _ h ↦ hR _ h

/-- **From the read's entry to the copy's end** (`R0`), or a stop entry. -/
theorem to_R0 (B : r.BPre a) (hp : Placed code k) (hO : OverSpec r.c.rt r.c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k E (r.qE a) g st)
    (h54 : g 54 = BitVec.ofNat 64 o3) :
    Eventually (step1 Host.exe) (R0Goal k r a o3) st := by
  have P := B.pre
  obtain ⟨hg, -, h30g, σc, hc, tbc, hS, -⟩ := hA.p
  set EE := E.envAt k g st.data with hEE
  obtain ⟨-, h1, -, -, -⟩ := env_gh (k := k) (B := E) (more := []) rfl hg (d := st.data)
  have L : SegLoads EE hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have hacl := B.c_lt
  have h30 : EE.vars 30 = BitVec.ofNat 64 a := h30g
  obtain ⟨-, -, o3', o4⟩ := RowKit.own_evals_of L (v30_low h30) hacl
  have o0 := Arith.Reads.ownT_eval (env := EE) (Sym.reg .rax) (Sym.reg .rdi) L.lo1 L.hi1
    (v30_low h30) L.lt.1 L.lt.2.1 hacl
  have o5 := Deref.Bumps.page_test L h30 hacl
  obtain ⟨ov0, ov1⟩ := ok_E_O
  obtain ⟨u0, u1, u2⟩ := used_E
  obtain ⟨rE, rP, rCo, -, -, -, -, -, -, -, -, -, rwE, -⟩ := rsp_read
  have hu_of : ∀ {S : SState} {d' : MachineData}, UsedT S → Match EE S d' →
      WordAt d'.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (a + 1)) := fun hw hm ↦
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 248) (n := 8) (by decide) (v := usedT) hw
      (usedT_eval h30 hacl L.used L.lt.2.2.2.2.2.1)
      (by have := L.lt.2.2.2.2.2.1; simp only [Nat.max_def]; split <;> omega) (by decide)
  have page : ∀ st1 : MachineState, Match EE wE.S0 st1.data →
      st1.pc = Host.addrOf (k + 4644) → r.s.own a = true → a / pageCells < r.c.n →
      Eventually (step1 Host.exe) (R0Goal k r a o3) st1 := by
    intro st1 hm hpc hown hpg
    have hP := RowKit.RC.entry_page_u B hiS_ok (A := E) rfl rE hA hm hpc (σx := σown)
      (by decide) (by decide) ok_E_P (hu_of u0 hm) hown hpg
    refine hP.walk hp wP ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl
    have hC := RowKit.RC.page_cell B offS_ok rP hP hm2 hpc2 ok_P_Co
    refine hC.walk hp wCo ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
    obtain ⟨hm3, -, hpc3⟩ := hl
    refine .done _ (.inl ⟨_, copy_own B hC hm3 hpc3 ?_ ?_ ?_ ?_⟩)
    · rw [gOf_keep (by decide)]; show (Sym.load 1 224 4).eval EE = _; exact L.lo1
    · rw [gOf_keep (by decide)]; show (Sym.load 1 228 4).eval EE = _; exact L.hi1
    · rw [gOf_keep (by decide)]; show usedT.eval EE = _
      exact usedT_eval h30 hacl L.used L.lt.2.2.2.2.2.1
    · rw [gOf_keep (by decide)]; show gOf (σPageOf hiS ++ σown) EE 54 = _
      rw [gOf_keep (by decide)]; exact h54
  have over : ∀ {S : SState}, overLeafOk [(0, 0, 8), (1, 248, 256)] E O T S = true → UsedT S →
      ∀ st1 : MachineState, Match EE S st1.data → Stop.Ok EE k st1 (.call overLabel 5288) →
      r.s.own a = false → Eventually (step1 Host.exe) (R0Goal k r a o3) st1 := by
    intro S hok hu st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    have hx : NativeRustcX64.Sym.low .W32 (T.eval EE) = BitVec.ofNat 32 a := T_low h30 hacl
    have hu' := hu_of hu hm
    rw [O_eq] at hcall hcov
    have h1 := RowKit.RC.entry_over_u B hO (A := E) rfl rE hA hm hpc hcall hwl hcov hhb hrsp1 hrdi
      hrsi hx hu' hown
    refine h1.bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine h2.walk hp wO ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      exact .done _ (.inl ⟨_, copy_over B h2 hm3 hpc3
        ((RowKit.RC.gC_keep (by decide) (by decide)).trans h54)⟩)
    · exact .done _ (.inr h2)
  -- the leaves: 9665, 4644 (state `S0`), `over` (`S1`, `S2`), 9665, 4644 (`S0`)
  refine hA.walk hp wE ⟨trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk EE _ at hc <;>
    simp only [CondsOk, AllOf, o0, o3', o4, o5, Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact panic_at hp rfl hA rwE hm hpc fun _ h ↦ .inr h
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · exact over ov0 u1 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact over ov1 u2 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact panic_at hp rfl hA rwE hm hpc fun _ h ↦ .inr h
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Read
