module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
import Mathlib.Tactic.IntervalCases
import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: the cuts' frame

The write runs its cuts as `At2` over its own entry `W.m` (`WritePre`), with `fsz = 8`, as a
`PutKit` piece (`px W`): its context the handler's at the entry (`pctx`), its own ghosts (`wEx`,
from `50`) those of the write's cuts (`Write.Cuts`): the g-power table, the lookup, `pc + 2`,
`fp`, the mode byte, `a3`, the strides' count and pointer. So `PutKit`'s glue (`Stepped`,
`stepped_write`, `seg_callW`, ...) serves the write's steps.

- `WCtx`, `WPre`: the write's entry and its facts (`WritePre` and `Mid`'s step's witnesses);
- `ent_at`: the entry is at the cut `ent`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg out_ga out_lookup)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE ExOk Stepped regions_rs base_rs)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- **The write's entry**: the handler's context `c`, the mode, the cells `a2`, `a3`, the machine
`s`, the entry's machine `m`; `Mid`'s step's runtime `σ1`, tables `h1`, `TABLE` `tb1`. -/
structure WCtx where
  c : OpCtx
  mode : DerefMode
  a2 : Nat
  a3 : Nat
  s : SegMem GPow
  m : MachineData
  σ1 : RtState
  h1 : SegHdrs
  tb1 : Option GPowHdr
  /-- The 8 bytes at `32(%rsp)`, `a2` their low 32 bits. -/
  v32 : Nat

/-- The write's handler context: `c`'s, the machine `s` at `m`. -/
def pctx (W : WCtx) : HCtx :=
  { W.c.toHCtx with σ := W.σ1, h := W.h1, s := W.s, tb := W.tb1, m0 := W.m }

/-- **The write's own ghosts**: the g-power table (`50`), the lookup (`51`), `pc + 2` (`52`),
`fp` (`53`), the mode byte (`55`), `a3` (`56`), the strides' count and pointer (`57`, `58`). -/
def wEx [Kraken.Labels] (W : WCtx) : List (Nat × BitVec 64) :=
  [(50, W.c.ga), (51, addrOf spillLabel), (52, BitVec.ofNat 64 (W.c.pc + 2)),
    (53, BitVec.ofNat 64 W.c.fp), (55, BitVec.ofNat 64 (modeByte W.mode)),
    (56, BitVec.ofNat 64 W.a3), (57, BitVec.ofNat 64 W.s.mem.g.strides.size),
    (58, W.c.gh.strides), (63, BitVec.ofNat 64 W.v32)]

/-- **The write as a `PutKit` piece**: the context `pctx W`, the cell `a2`, no word yet. -/
def px [Kraken.Labels] (W : WCtx) : PCtx := ⟨pctx W, W.a2, 0, wEx W⟩

/-- **The write's entry facts**: `WritePre` and its step with the witnesses `W`. -/
structure WPre [Kraken.Labels] (W : WCtx) : Prop where
  pre : WritePre W.c W.mode W.a2 W.a3 W.s W.m
  step : SegStep W.c.rt (W.c.S + 8) W.c.σ W.c.sa W.c.h W.c.s W.c.pg W.c.pgt W.c.ga W.c.n W.c.gh
    W.c.tb W.c.W W.σ1 W.h1 W.s W.tb1 W.c.m0 W.m
  rows : RowsAt W.σ1 W.m.dmem W.c.R W.s.seg W.c.rs
  on : SegOn W.c.rt (W.c.S + 8) W.σ1 W.c.sa W.h1 W.s W.c.pg W.c.pgt W.c.ga W.c.n W.c.gh W.tb1 W.m
  frame : FrameOk W.σ1 W.m.dmem W.c.R W.c.sa W.h1 W.s W.c.pg W.c.pgt W.c.ga W.c.n W.c.gh W.tb1
  lk : ∀ l ∈ lookupLabels, OffTable W.tb1 [(addrOf l, 16)]
  rowsOff : Arith.RowsOff W.c W.h1 W.s W.tb1
  a2W8 : WordAt W.m.dmem (W.c.R + 32#64) 8 W.v32
  v32a : W.v32 % 2 ^ 32 = W.a2

/-- The frame range the write writes before the put: `a3`'s copy at `24(%rsp)`. -/
def frW : List (Nat × Nat) := [(24, 8)]

/-- At the entry: the kit's facts on the entry's machine. -/
def PEnt [Kraken.Labels] (W : WCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF (px W) frW W.s fun _ ↦ True

/-- **At cut `B` under `P`**, for some ghosts. -/
def AtW [Host] (k : Nat) (W : WCtx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (st : MachineState) : Prop :=
  ∃ g, At2 k W.m 8 (Out (pctx W)) NoH B P g st

end

public section

variable [Host] {k : Nat} {W : WCtx}

/-- **The write's entry facts** from `WritePre`. -/
theorem exists_wpre {c : OpCtx} {mode : DerefMode} {a2 a3 : Nat} {s : SegMem GPow}
    {m : MachineData} (hM : WritePre c mode a2 a3 s m) :
    ∃ σ1 h1 tb1 v32, WPre ⟨c, mode, a2, a3, s, m, σ1, h1, tb1, v32⟩ := by
  obtain ⟨σ1, h1, tb1, hs, hr, hon, hf, hlk, hro⟩ := hM.step
  have hmap : Mapped m.dmem (c.R + 32#64) 8 := fun i hi ↦ by
    have := hf.mapped (40 + i) (by simp only [frameReg, frameRegBytes]; omega)
    rwa [show (frameReg c.R).1 + BitVec.ofNat 64 (40 + i) = c.R + 32#64 + BitVec.ofNat 64 i by
      simp only [frameReg]
      rw [show 40 + i = 8 + 32 + i by omega, BitVec.ofNat_add, BitVec.ofNat_add]
      ring] at this
  have h4 : a2 < 2 ^ 32 := by
    have := hM.a2Lt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  refine ⟨σ1, h1, tb1, wordOf m.dmem (c.R + 32#64) 8, hM, hs, hr, hon, hf, hlk, hro, ⟨hmap, rfl⟩,
    ?_⟩
  show wordOf m.dmem (c.R + 32#64) (4 + 4) % 2 ^ 32 = a2
  rw [ProverX64V3Clmul.Pool.GPowers.wordOf_add, hM.a2W.2, show (256 : Nat) ^ 4 = 2 ^ 32 from rfl,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h4]

/-- **The entry is a handler's frame.** -/
theorem hframe (H : WPre W) : HFrame (pctx W) where
  rsp := H.pre.rsp
  on := H.on
  align := H.pre.align
  frame := H.frame
  lookupsOff := H.lk
  ownPaged := ownPaged_of_own H.pre.ownPaged H.pre.own

omit [Host] in
theorem wEx_ok [Kraken.Labels] : ExOk (px W) := by
  intro p hp
  simp only [px, wEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

/-- The write's own ghosts among a cut's. -/
structure WGh [Kraken.Labels] (W : WCtx) (g : Nat → BitVec 64) : Prop where
  ga : g 50 = W.c.ga
  lk : g 51 = addrOf spillLabel
  pc2 : g 52 = BitVec.ofNat 64 (W.c.pc + 2)
  fp : g 53 = BitVec.ofNat 64 W.c.fp
  mode : g 55 = BitVec.ofNat 64 (modeByte W.mode)
  a3 : g 56 = BitVec.ofNat 64 W.a3
  ns : g 57 = BitVec.ofNat 64 W.s.mem.g.strides.size
  sp : g 58 = W.c.gh.strides
  v32 : g 63 = BitVec.ofNat 64 W.v32

omit [Host] in
theorem wgh [Kraken.Labels] {g : Nat → BitVec 64} (hg : Gh (px W) g) : WGh W g := by
  have e : ∀ p ∈ wEx W, g p.1 = p.2 := hg.ex
  simp only [wEx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1,
    e.2.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.2⟩

/-- The regions of a cut over `rsW`. -/
theorem regions_rsW {B : Cut2} (hrs : B.rs = rsW) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, 2808), (g 20, 272), (g 50, 648), (g 51, 16)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsW]

/-- The regions of a cut over `rsW` at the kit's ghosts. -/
theorem regions_rsW' {B : Cut2} (hrs : B.rs = rsW) {g : Nat → BitVec 64} (hg : Gh (px W) g)
    {d : MachineData} :
    (B.envAt k g d).regions = [(W.c.R - 8#64, 2808), (W.c.sa, 272), (W.c.ga, 648),
      (addrOf spillLabel, 16)] := by
  rw [regions_rsW (k := k) hrs, hg.base, hg.sa, (wgh hg).ga, (wgh hg).lk]
  rfl

omit [Host] in
theorem spill_mem : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]

/-- **A cut over `rsW` is well formed**, at memory where its regions are mapped. -/
theorem wf_rsW (H : WPre W) {B : Cut2} (hrs : B.rs = rsW) (hro : B.ro = [2, 3, 4, 5])
    {g : Nat → BitVec 64} (hg : Gh (px W) g) {d : MachineData}
    (hmap : AllOf (fun e : BitVec 64 × Nat ↦ Mapped d.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
      [(W.c.R - 8#64, 2808), (W.c.sa, 272), (W.c.ga, 648), (addrOf spillLabel, 16)]) :
    (B.envAt k g d).WFRo := by
  have HF := hframe H
  have hreg := regions_rsW' (k := k) hrs hg (d := d)
  have A01 := H.frame.seg (W.c.sa, segBytes) List.mem_cons_self
  have A02 := H.frame.seg (W.c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have A03 := (H.frame.lookups spillLabel spill_mem _ List.mem_cons_self).symm
  have A12 := (List.pairwise_cons.1 H.on.held.disj.2).1 (W.c.ga, gpowBytes) List.mem_cons_self
  have A13 := ((H.on.held.consts (W.c.sa, segBytes) List.mem_cons_self).1 spillLabel
    spill_mem).symm
  refine Env.wf_of_ro (by rw [hreg]; exact hmap) ?_
  intro r r' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  have hro' : (B.envAt k g d).roRegions = [2, 3, 4, 5] := by
    simp [Cut.envAt, Cut.env, Env.ofMachine, hro]
  rw [hro'] at hr
  interval_cases r <;> simp at hr <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne | exact A01 | exact A02 | exact A03 | exact A01.symm
    | exact A12 | exact A13

/-- The regions of `rsW`, mapped and not wrapping, at memory that keeps the entry's. -/
theorem rsW_ok (H : WPre W) {d : DataMem} (hk : Kept W.m.dmem d) :
    AllOf (fun e : BitVec 64 × Nat ↦ Mapped d e.1 e.2 ∧ NoWrap e.1 e.2)
      [(W.c.R - 8#64, 2808), (W.c.sa, 272), (W.c.ga, 648), (addrOf spillLabel, 16)] := by
  have hlk := H.on.consts.1 spillLabel spill_mem
  have hmS := H.on.held.mapped (W.c.sa, segBytes) List.mem_cons_self
  have hmG := H.on.held.mapped (W.c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnS := H.on.held.disj.1 (W.c.sa, segBytes) List.mem_cons_self
  have hnG := H.on.held.disj.1 (W.c.ga, gpowBytes) (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨⟨fun i hi ↦ hk _ (H.frame.mapped i hi), H.frame.noWrap⟩,
    ⟨fun i hi ↦ hk _ (hmS i hi), hnS⟩, ⟨fun i hi ↦ hk _ (hmG i hi), hnG⟩,
    ⟨fun i hi ↦ hk _ ?_, hlk.2.2.1⟩, trivial⟩
  have := hlk.1 i (by simp [Field.Inv.spillBytes]; omega)
  rw [this]; rfl

/-- The bases of a cut over `rsW`. -/
theorem base_rsW {B : Cut2} (hrs : B.rs = rsW) {g : Nat → BitVec 64} (hg : Gh (px W) g)
    {d : MachineData} :
    (B.envAt k g d).base 0 = W.c.R - 8#64 ∧ (B.envAt k g d).base 1 = W.c.sa ∧
      (B.envAt k g d).base 2 = W.c.ga ∧ (B.envAt k g d).base 3 = addrOf spillLabel := by
  simp [Env.base, regions_rsW' (k := k) hrs hg]

/-- **No byte of a `rsW` region is the callees' outer memory.** -/
theorem rsW_outer (H : WPre W) {B : Cut2} (hrs : B.rs = rsW) {g : Nat → BitVec 64}
    (hg : Gh (px W) g) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬ Out (pctx W) (b + BitVec.ofNat 64 i) := by
  intro r b n hr
  have hreg := regions_rsW' (k := 0) hrs hg (d := d)
  have hr' : (B.envAt 0 g d).regions[r]? = some (b, n) := hr
  rw [hreg] at hr'
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hr').1
  have HF := hframe H
  interval_cases r <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
  · exact out_frame HF
  · exact out_seg HF
  · exact out_ga HF
  · exact out_lookup HF

/-- **The lookup's alignment**, region 3, as the cuts' bound states it. -/
theorem lk_bound (H : WPre W) {env : Env} (hb : env.base 3 = addrOf spillLabel) :
    ((alignFact 3 16).1.eval env).toNat < (alignFact 3 16).2 := by
  have hlk := H.on.consts.1 spillLabel spill_mem
  show (BinOp.apply .and .W64 (env.base 3 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := hlk.2.1
  omega

/-- **The entry's ghosts are kept ghosts.** -/
theorem gE_gh (H : WPre W) : Gh (px W) (gE (px W)) := PutKit.gE_gh (hframe H) wEx_ok

/-- The entry's numbers. -/
theorem fp_lt (H : WPre W) : W.c.fp < 2 ^ 32 := by
  have := FrameAddress.wordAt_lt H.pre.fpW; simpa using this

/-- **The entry's state matches the cut `ent`.** -/
theorem ent_match (H : WPre W) : Match (ent.envAt k (gE (px W)) W.m) ent.S W.m := by
  have hg := gE_gh H
  have hw := wgh hg
  obtain ⟨b0, b1, b2, b3⟩ := base_rsW (k := k) (B := ent) rfl hg (d := W.m)
  have P := H.pre
  have hG := H.on.held.gpow
  have hF := H.on.held.full
  have hlk := H.on.consts.1 spillLabel spill_mem
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw' i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [ent, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf W.m = (ent.envAt k _ W.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show W.m.regs.get64 .rbp = gE (px W) 52
      rw [hw.pc2]
      exact BitVec.eq_of_toNat_eq (by
        rw [show W.m.regs.get64 .rbp = reg W.m .rbp from rfl, P.rbp,
          FrameAddress.toNat_ofNat_lt (by have := P.rbp ▸ (reg W.m .rbp).isLt; omega)])
    · exact ((PutKit.gE_fixed (X := px W)).regs .r15).symm
  · simp only [ent, mkCut, frameWords, roWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw'
    change W.m.dmem.get? ((ent.envAt k _ W.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (ent.envAt k _ W.m)) i)
    rcases hw' with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
        rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.segW)) ?_ i hi
      show ((ent.envAt k _ W.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.modeW)
        (by show (gE (px W) 55).toNat = _; rw [hw.mode]
            exact toNat_ofNat_of_wordAt P.modeW (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.a3W)
        (by show (gE (px W) 56).toNat = _; rw [hw.a3]
            exact toNat_ofNat_of_wordAt P.a3W le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW H.a2W8)
        (by show (gE (px W) 63).toNat = _; rw [hw.v32]
            exact toNat_ofNat_of_wordAt H.a2W8 le_rfl) i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW P.c27.1) rfl i hi
    · rw [b0]; exact known_of_wordAt (FrameAddress.frameW P.c27.2) rfl i hi
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW P.cacheW) ?_ i hi
      show ((ent.envAt k _ W.m).base 1 + BitVec.ofInt 64 192).toNat = _
      rw [b1]; rfl
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.fp64W)
        (by show (gE (px W) 53).toNat = _; rw [hw.fp]
            exact toNat_ofNat_of_wordAt P.fp64W le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.fpW)
        (by show (gE (px W) 53).toNat = _; rw [hw.fp]
            exact toNat_ofNat_of_wordAt P.fpW (by decide)) i hi
    · rw [b1]
      refine known_of_wordAt hF.g ?_ i hi
      show ((ent.envAt k _ W.m).base 2 + BitVec.ofInt 64 0).toNat = _
      rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b2]
      exact known_of_wordAt hG.1.2.2.1
        (by show (gE (px W) 57).toNat = _; rw [hw.ns]
            exact toNat_ofNat_of_wordAt hG.1.2.2.1 le_rfl) i hi
    · rw [b2]
      exact known_of_wordAt hG.1.2.1 (by show (gE (px W) 58).toNat = _; rw [hw.sp]) i hi
    · rw [b3]
      show W.m.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
      rw [hlk.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl
    · rw [b3]
      show W.m.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
      rw [hlk.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
      interval_cases i <;> rfl
  · simp only [ent, mkCut, List.mem_singleton] at hp
    subst hp
    exact b3
  · simp only [ent, mkCut, lkBound, List.mem_singleton] at hp
    subst hp
    exact lk_bound H b3

/-- **The entry is at the cut `ent`.** -/
theorem ent_at (H : WPre W) :
    At2 k W.m 8 (Out (pctx W)) NoH ent (PEnt W) (gE (px W)) ⟨W.m, Host.addrOf (k + 6503)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed (X := px W)
  wf := wf_rsW H rfl rfl (gE_gh H) (rsW_ok H (fun _ h ↦ h))
  m := ent_match H
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := rsW_outer H (B := ent) rfl (gE_gh H) (d := W.m) r b n hr
  born r hr := by cases hr
  p := ⟨gE_gh H, H.pre.df, PutKit.stepped_refl (hframe H)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
