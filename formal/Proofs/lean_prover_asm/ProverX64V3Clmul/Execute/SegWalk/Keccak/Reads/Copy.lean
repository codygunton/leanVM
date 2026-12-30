module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Copy
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: from a read's entry to the copy's end

From a read's entry `E` (`RowKit`'s `qE` of the cell `a`): `ensure`, the own test, then the cell's
low limbs copied to `96(%rsp)` and its top limb to RDI, `used` and the abandoned flag written, to
`R0` (5027), the machine the copy's (`Deref.Read.copyM`, the same `Machine::read` prefix):

- an own cell below the pages' count: the kit's `entry_page_u`, `page_cell`, then `copy_own`;
- any other: the kit's `entry_over_u` (`Segment::over`), then `copy_over`;
- a page past the pages' count (the bounds panic, 9665): dead, an own cell's page is one of the
  `n` (`ownPaged`).

`to_R0` composes them. The ghosts of the loop (`keepG`: the flags, R12, the counter, the limbs, the
cells) are kept by every edge (`GV`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC PageIdx CellOff rs0 σPageOf σCellOf)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (env_gh loads leaf_same leaf_seg base_gh
  regions_gh stop_at)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat lanes_cell load_of)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.RC (gOf_keep)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump (s1 x0 sO)
open ProverX64V3Clmul.Execute.SegWalk.Deref.Read (copyM copyM_fields copyM_own copyM_over
  read_fst slot_own slot_over keep_w copyM_used ab_ite sameBody_own sameBody_over v30_low)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The ghosts the loop keeps across a read**: the flags' words (50, 52), `midW`'s (54, 57 to 59),
R12 (55), the counter (56), the limbs' words (120 to 153), the cells' (100 to 116), the
row's counts' (200 to 229). -/
def keepG : List Nat := [50, 52, 54, 55, 56, 57, 58, 59] ++ (List.range 34).map (120 + ·) ++ (List.range 17).map (100 + ·) ++
  (List.range 30).map (200 + ·)

/-- The ghosts `keepG` hold `v`'s values. -/
def GV (v g : Nat → BitVec 64) : Prop := ∀ j ∈ keepG, g j = v j

/-- The ghosts `25`, `26`, `28` hold `w`'s lanes. -/
def LanesAt (g : Nat → BitVec 64) (w : LeanVM.Parameters.E) : Prop :=
  g 25 = w.c0.lane.toBitVec ∧ g 26 = w.c1.lane.toBitVec ∧ g 28 = w.c2.lane.toBitVec

end

public section

variable {v : Nat → BitVec 64}

/-- `GV` across an edge whose `σ` keeps `keepG`. -/
theorem GV.gOf [Host] {σ : List (Nat × Sym)}
    (hσ : keepG.all (fun j ↦ σ.lookup j == none) = true) {env : Env} (h : GV v env.vars) :
    GV v (gOf σ env) := fun j hj ↦ by
  have := List.all_eq_true.1 hσ j hj
  simp only [beq_iff_eq] at this
  exact (gOf_keep this).trans (h j hj)

/-- `GV` across a call whose `σ` and results keep `keepG`. -/
theorem GV.gC [Host] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hσ : keepG.all (fun j ↦ σ.lookup j == none && !(res.map (·.2)).contains j) = true)
    {env : Env} {d : MachineData} (h : GV v env.vars) : GV v (gC σ res [] env d) := fun j hj ↦ by
  have := List.all_eq_true.1 hσ j hj
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  exact (RowKit.RC.gC_keep this.1 this.2).trans (h j hj)

/-! ## The code's values -/

section eval

variable [Kraken.Labels] {env : Env} {a : Nat}

theorem T_low (h30 : env.vars 30 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    NativeRustcX64.Sym.low .W32 (T.eval env) = BitVec.ofNat 32 a :=
  Deref.Read.T_low h30 ha

theorem hiS_ok : PageIdx hiS := Deref.Read.hiS_ok

theorem offS_ok : CellOff offS := fun env c h30 ↦ by
  have e : (Sym.un (.zext .W16) .W32 (.var 30)).eval env = BitVec.ofNat 64 (c % 65536) := by
    simp only [Sym.eval, h30]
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

end eval

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC} {a : Nat}

/-- **The bytes of a row piece of the handler are the run's.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Under.rc (h : Under ρ k r.c.toHCtx) (P : r.Pre) (hr : SegMem.SameRanges r.c.s r.s) (hrm : Room ρ r.s 1 1) : Under ρ k r.ctx :=
  ⟨h.code, h.ok, h.full, P.hin h.hin hr hrm⟩

omit [Host] in
/-- The copy keeps the ranges. -/
theorem copyM_ranges {T : Type} (s : SegMem T) (a : Nat) : SegMem.SameRanges s (copyM s a) := by
  have h := ((SegMem.ensure_core s a).trans (SegMem.slot_core (s.ensure a) a)).1
  unfold copyM
  split
  · exact h.trans (SegMem.abandon_core _).1
  · exact h

/-! ## `96(%rsp)` aligned -/

omit [Host] in
/-- **`96(%rsp)` is 16-aligned** (region 0's `104`), RSP `R` 16-aligned. -/
theorem al96_ok [Kraken.Labels] {R : BitVec 64} (hal : R.toNat % 16 = 0) {env : Env}
    (hb : env.base 0 = R - 8#64) : ((alignFactAt 0 104 16).1.eval env).toNat < 1 := by
  have al : (R + BitVec.ofNat 64 96).toNat % 2 ^ 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (show 2 ^ 4 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide))]
    omega
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64, hb, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show R - 8#64 + BitVec.ofInt 64 ((104 : Nat) : Int) = R + BitVec.ofNat 64 96 by
      rw [show BitVec.ofInt 64 ((104 : Nat) : Int) = 8#64 + BitVec.ofNat 64 96 from rfl]; ring,
    al]
  decide

/-- **A walk from a cut with `96(%rsp)` aligned** (`al96`). -/
theorem At.walk96 (P : r.Pre) (hp : Under ρ k r.ctx) {A : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ more) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st) (hin : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g) {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts A.i (al96 A.S) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually ρ.tr R st') lv) :
    Eventually ρ.tr R st :=
  hp.walk_then hw hA.wf hin hret hA.pc
    (hA.m.withBound (al96_ok P.align (base_gh (k := k) hrs hA.p.1).1)) cont

/-! ## The facts at `R0` -/

/-- **At `R0`**: the cell `a` in ghost 30, the own range's ends in ghosts 41 and 42, the read's
lanes in 25, 26, 28; the machine on its segment as the copy's `copyM`; the loop's ghosts. -/
@[expose] def Q0 [Kraken.Labels] (r : RC) (a : Nat) (v : Nat → BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  g 30 = BitVec.ofNat 64 a ∧ g 41 = BitVec.ofNat 64 r.s.seg.own.1.1 ∧
    g 42 = BitVec.ofNat 64 r.s.seg.own.1.2 ∧ LanesAt g (r.s.read a).1 ∧
    r.SegQ (copyM r.s a) RowKit.anyE d ∧ GV v g

/-- The goal of the run to `R0`. -/
abbrev R0Goal (ρ : RunCfg) (k : Nat) (r : RC) (a : Nat) (v : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ g, r.At k R0 (Q0 r a v) g st) ∨ ρ.Stp st

/-! ## The copy -/

/-- **The copy's leaf keeps the machine on its segment**: from a cut whose region 3 (ghost `j`) is
the cell `x` read, the machine `sc`, a leaf that writes `used` (`u`), the abandoned flag (`abS`)
and the low limbs' copy: the machine `sc'`, alike but for `used` and the abandoned flag. -/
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
    rcases hq with rfl | rfl | rfl <;> dsimp only at hbq hlo hhi
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact hns ((inRange_toNat hnw248).2 ⟨by omega, by omega⟩)
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact hns ((inRange_toNat hnw248).2 ⟨by omega, by omega⟩)
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact foot_not_frame H hF hfoot ((inRange_toNat hnwF).2 ⟨by omega, by omega⟩)
  have H' := H.scalars hk hag hmem hb hsc
  exact leaf_seg P.toLoc hrs hrsp hA hS hm hok (by decide)
    (fun _ ⟨q, hq, _⟩ ↦ by simp [limCopy] at hq) hb.own (by rw [hmem]) H'

/-- **An own cell's copy** (`Co` to `R0`): the read's lanes the cell's, `used` the entry's leaf's
(ghost 43), the abandoned flag; the machine `copyM`. -/
theorem copy_own (B : r.BPre a) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k Co (r.qCell a) g st) (hm : Match (Co.envAt k g st.data) wCo.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + R0.i))
    (h41 : g 41 = BitVec.ofNat 64 r.s.seg.own.1.1) (h42 : g 42 = BitVec.ofNat 64 r.s.seg.own.1.2)
    (h43 : g 43 = BitVec.ofNat 64 (max r.s.seg.used (a + 1))) (hv : GV v g) :
    r.At k R0 (Q0 r a v) (gOf σlanes (Co.envAt k g st.data)) st' := by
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
  have hrspCo : Co.S.reg .rsp = some (.ptr 0 8) := rsp_read.2.2.1
  have hSeg : r.Seg σc hc (copyM r.s a) tbc st'.data :=
    copy_seg P (A := Co) rfl hrspCo hA hS hm hok hw hcell (sameBody_own hown)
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
    ⟨(gOf_keep (by decide)).trans h30, (gOf_keep (by decide)).trans h41,
      (gOf_keep (by decide)).trans h42, ?_, ⟨σc, hc, tbc, hSeg, trivial⟩, GV.gOf (by decide +kernel) hv⟩
  rw [hp]
  exact ⟨l0, l1, l2⟩

/-- **Any other cell's copy** (`O` to `R0`): the read's lanes the overlay cell's, `used` again,
the abandoned flag; the machine `copyM` (`afterOver`). -/
theorem copy_over (B : r.BPre a) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k O (r.qOver a) g st) (hm : Match (O.envAt k g st.data) wO.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + R0.i)) (hv : GV v g) :
    r.At k R0 (Q0 r a v) (gOf σlanesO (O.envAt k g st.data)) st' := by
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
  have hrspO : O.S.reg .rsp = some (.ptr 0 8) := rsp_read.2.2.2.1
  have hSeg : r.Seg σc hc (copyM r.s a) tbc st'.data :=
    copy_seg P (A := O) rfl hrspO hA hS hm hok hw hcell (sameBody_over hown)
      (by rw [(copyM_fields r.s a).1, sO, hom]; rfl)
      (by rw [hafter]; split <;> rfl) (by rw [hafter]; split <;> rfl)
      (by
        rw [RowKit.usedS_eval h30 L.used (by rw [hsu]; exact hul) (by omega), copyM_used, hsu,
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
    ⟨(gOf_keep (by decide)).trans h30, ?_, ?_, ?_, ⟨σc, hc, tbc, hSeg, trivial⟩,
      GV.gOf (by decide +kernel) hv⟩
  · show (Sym.load 1 224 4).eval _ = _
    rw [L.lo1, hso]
  · show (Sym.load 1 228 4).eval _ = _
    rw [L.hi1, hso]
  · rw [hp]
    exact ⟨l0, l1, l2⟩

/-! ## From the entry to `R0` -/

omit [Host] in
/-- `O` as the kit's constructor states it. -/
theorem O_eq : O = RowKit.overOf readDirty 5014 (keepR ++ [(.r14, .ptr 1 0), (.rbx, .var 30),
    (.r13, .var 30), (.rbp, RowKit.ac1S), (.rax, .ptr 3 0)]) keepW 0 := rfl

/-- **From a read's entry to the copy's end** (`R0`), or a stop entry. -/
theorem to_R0 (B : r.BPre a) (hp : Under ρ k r.ctx) (hO : OverE ρ r.c.rt r.c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k E (r.qE a) g st) (hv : GV v g) :
    Eventually ρ.tr (R0Goal ρ k r a v) st := by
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
  obtain ⟨rE, rP, -⟩ := rsp_read
  have hpo : ∀ t, r.s.own t = true → t < pageCells * r.c.n := B.pre.hf.ownPaged
  have hul0 := L.lt.2.2.2.2.2.1
  have hu_of : ∀ {S : SState} {d' : MachineData}, UsedW S → Match EE S d' →
      WordAt d'.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (a + 1)) := fun hw hm ↦
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 248) (n := 8) (by decide) (v := RowKit.usedS) hw
      (RowKit.usedS_eval h30 L.used hul0 (by omega))
      (by simp only [Nat.max_def]; split <;> omega) (by decide)
  have page : ∀ st1 : MachineState, Match EE wE.S0 st1.data →
      st1.pc = Host.addrOf (k + 5003) → r.s.own a = true → a / pageCells < r.c.n →
      Eventually ρ.tr (R0Goal ρ k r a v) st1 := by
    intro st1 hm hpc hown hpg
    have hP := RowKit.RC.entry_page_u B.toBLoc hiS_ok (A := E) rfl rE hA hm hpc (σx := σown)
      (by decide) (by decide) ok_E_P (hu_of u0 hm) hown hpg
    refine hp.walk hP (hP.cut_page hp.ok hp.hin) wP ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl
    have hC := RowKit.RC.page_cell B.toBLoc offS_ok rP hP hm2 hpc2 ok_P_Co
    refine At.walk96 B.pre hp (more := [(22, 32)]) rfl hC (hC.cut_cell hp.ok hp.hin) wCo ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
    obtain ⟨hm3, -, hpc3⟩ := hl
    refine .done _ (.inl ⟨_, copy_own B hC hm3 hpc3 ?_ ?_ ?_ ?_⟩)
    · rw [gOf_keep (by decide)]; show (Sym.load 1 224 4).eval EE = _; exact L.lo1
    · rw [gOf_keep (by decide)]; show (Sym.load 1 228 4).eval EE = _; exact L.hi1
    · rw [gOf_keep (by decide)]; show RowKit.usedS.eval EE = _
      exact RowKit.usedS_eval h30 L.used hul0 (by omega)
    · exact GV.gOf (by decide +kernel) (GV.gOf (by decide +kernel) hv)
  have over : ∀ {S : SState}, overLeafOk [(0, 0, 8), (1, 248, 256)] E O T S = true → UsedW S →
      ∀ st1 : MachineState, Match EE S st1.data → Stop.Ok EE k st1 (.call overLabel 5014) →
      r.s.own a = false → Eventually ρ.tr (R0Goal ρ k r a v) st1 := by
    intro S hok hu st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    have hx : NativeRustcX64.Sym.low .W32 (T.eval EE) = BitVec.ofNat 32 a := T_low h30 hacl
    have hu' := hu_of hu hm
    rw [O_eq] at hcall hcov
    have h1 := RowKit.RC.entry_over_u hp.full hp.hin B.toBLoc hO (A := E) rfl rE hA hm hpc hcall hwl hcov hhb hrsp1 hrdi
      hrsi hx hu' hown
    refine h1.bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · rw [← O_eq] at h2
      refine At.walk96 B.pre hp (more := [(23, 32)]) rfl h2 (h2.cut_over hp.ok hp.hin) wO ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      exact .done _ (.inl ⟨_, copy_over B h2 hm3 hpc3 (GV.gC (by decide +kernel) hv)⟩)
    · exact .done _ (.inr h2)
  -- the leaves: 9665 (dead), 5003 (state `S0`), `over` (`S1`, `S2`), 9665 (dead), 5003 (`S0`)
  refine hp.walk hA (hA.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wE ⟨trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk EE _ at hc <;>
    simp only [CondsOk, AllOf, o0, o3', o4, o5, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false', Bool.not_eq_true', and_true,
      not_lt] at hc
  · -- 9665: an own cell's page is one of the `n` (`ownPaged`), dead
    exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)
  · exact over ov0 u1 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · exact over ov1 u2 st1 hm hpc
      (Bool.eq_false_iff.2 fun h ↦ by rw [Deref.Bumps.own_iff] at h; omega)
  · -- 9665: an own cell's page is one of the `n` (`ownPaged`), dead
    exact absurd (ownPaged_page_lt hpo (t := a) ((Deref.Bumps.own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((Deref.Bumps.own_iff _ _).2 (by omega)) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
