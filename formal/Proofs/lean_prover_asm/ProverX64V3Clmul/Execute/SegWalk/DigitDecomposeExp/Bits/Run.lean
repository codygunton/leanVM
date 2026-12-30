module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits.Walks
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Run
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs.Tail
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Front
public import ProverX64V3Clmul.Execute.DigitArith
public import ProverX64V3Clmul.Execute.SegWalk.PieceFrame

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the digits' base: the run

From the digits' base (`Start.bitsC`, 3949, `Start.AtB`): the destination's tests at the hint's
offsets `24` (the tag), `28` (the offset) and `12` (`ndigits`), a stack run or `heap_base` and the
hint read again (`reHB`), to the loop's head (`headO`, `head_at`, then `Body.loop_run`), the next
hint when `ndigits = 0` (250), or the bits' fault through `ExecError::new` to the error exit 9580
(`ObsKit.bits_run`, `ObsKit.afterHB_runL`). The loop's bounds come from the code's own tests:
`ndigits` a `u32` (its 4-byte field), the run `bb + ndigits` below `MAX_CELLS` (the run's test).

- `tagD_eval`, `offD_eval`, `runD_eval`, `zeroD_eval`, `cellD_eval`, `maskS_eval`: the tests'
  values from the hint's fields;
- `errPath`, `walkErrB`, `walkAfterErrB`: the bits' fault's cuts and walks (`ObsKit.ErrPath`);
- `head_at`, `head_run`: the head's `Body.HeadAt` at `j = 0`, then the loop to the next hint;
- `reHB_run`, `bits_run`: from the hint read again after `heap_base`, from the digits' base: the
  handler's end (`Done`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt sub8_add)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre regions_rs cut_word lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (errExits kept putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done next_done hint_val gOf_nk frame_edge PHB
  heapBase_leaf bitsTag bitsOff bits_stack_ok runHC)
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (X fs fr TCtx NF res hdirty
  dirty_ok fr_ok)
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body (DL digitF maskV HeadAt LCtx)
open ProverX64V3Clmul.Execute.DigitArith (mask_apply)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS heapBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

/-! ## The tests -/

public section

variable [Kraken.Labels] {env : Env}

theorem tagD_eval {t : Nat} (h : env.load 2 24 4 = BitVec.ofNat 64 t) (ht : t < 2 ^ 32) :
    tagD.eval env = !decide (t = 1) := by
  simp only [tagD, SBool.eval, Sym.eval, h]
  rw [ObsKit.eq32 (ObsKit.low32_ofNat _) (ObsKit.low32_ofNat _) ht (by decide)]

theorem offD_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h28 : env.load 2 28 4 = BitVec.ofNat 64 b) : offD.eval env = BitVec.ofNat 64 (a + b) := by
  simp only [offD, Sym.eval, h55, h28, ObsKit.add64]

theorem runD_eval {a b n : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h28 : env.load 2 28 4 = BitVec.ofNat 64 b) (h12 : env.load 2 12 4 = BitVec.ofNat 64 n)
    (hlt : a + b + n < 2 ^ 64) : runD.eval env = decide (maxCells < a + b + n) := by
  simp only [runD, runSD, offD, SBool.eval, Sym.eval, h55, h28, h12, ObsKit.add64]
  exact ObsKit.past_eval hlt

theorem zeroD_eval {n : Nat} (h12 : env.load 2 12 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    zeroD.eval env = decide (n = 0) := by
  simp only [zeroD, SBool.eval, Sym.eval, h12]
  refine ObsKit.eq32 ?_ (ObsKit.low32_ofNat 0) hn (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

theorem cellD_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h28 : env.load 2 28 4 = BitVec.ofNat 64 b) (hlt : a + b < 2 ^ 64) :
    cellD.eval env = !decide (a + b < maxCells) := by
  simp only [cellD, SBool.eval]
  rw [offD_eval h55 h28]
  show (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (a + b)) (BitVec.ofNat 64 268435456)) = _
  rw [FrameAddress.ult_ofNat hlt (by decide)]
  rfl

/-- **The digit's mask** the code stores, from the hint's `digit_bits` byte. -/
theorem maskS_eval {db : Nat} (h16 : env.load 2 16 1 = BitVec.ofNat 64 db) (hdb : db ≤ 64) :
    maskS.eval env = BitVec.ofNat 64 (maskV db) := by
  have := mask_apply ⟨db, by omega⟩
  show (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (UnOp.apply (.zext .W8) .W32 (env.load 2 16 1)) (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) then
      BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615)
        (UnOp.apply (.zext .W8) .W32 (env.load 2 16 1))
    else BitVec.ofNat 64 0) = _
  rw [h16]
  exact this

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {y : Obs.DHint}

local notation "XX" => X c y
local notation "RES" => res c y

/-! ## The hint's fields -/

namespace TCtx'

variable (T : TCtx ρ k c y)
include T

theorem w12 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 12) 4 y.ndigits :=
  (T.H.fields (12, 4, y.ndigits) (by simp [fs])).1

theorem w16 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 16) 4 y.digitBits :=
  (T.H.fields (16, 4, y.digitBits) (by simp [fs])).1

theorem w24 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 24) 4 (bitsTag y.dst) :=
  (T.H.fields (24, 4, bitsTag y.dst) (by simp [fs])).1

theorem w28 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 28) 4 (bitsOff y.dst) :=
  (T.H.fields (28, 4, bitsOff y.dst) (by simp [fs])).1

/-- `digit_bits` as the byte the code reads. -/
theorem w16b : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 16) 1 y.digitBits :=
  Body.wordAt_byte0 (w16 T) (by have := T.hdb; omega)

/-- `ndigits` is a `u32`: its field's 4 bytes. -/
theorem nd32 : y.ndigits < 2 ^ 32 :=
  lt_of_lt_of_eq (FrameAddress.wordAt_lt (w12 T)) (by decide)

theorem tag32 : bitsTag y.dst < 2 ^ 32 :=
  lt_of_lt_of_eq (FrameAddress.wordAt_lt (w24 T)) (by decide)

theorem off32 : bitsOff y.dst < 2 ^ 32 :=
  lt_of_lt_of_eq (FrameAddress.wordAt_lt (w28 T)) (by decide)

end TCtx'

/-! ## The bits' fault: the error exit 9580 -/

omit [Host] in
/-- The bits' fault's cuts and checks (`ObsKit.ErrPath`). -/
theorem errPath : ObsKit.ErrPath errB afterErrB exitErrB wErrB.S0 wAfterErrB.S0 Obs.limErrB fwRs :=
  ⟨rfl, rfl, rfl, ok_errB.1, ok_errB.2.1, by decide, ok_errB.2.2.1, ok_errB.2.2.2.1,
    ok_errB.2.2.2.2.1, ok_errB.2.2.2.2.2.1, ok_errB.2.2.2.2.2.2.1, ok_errB.2.2.2.2.2.2.2, rfl, rfl,
    rfl, ok_afterErrB.1, ok_afterErrB.2, rfl, rfl, rfl, rfl, rfl, dirty_ok⟩

theorem walkErrB (hp : On ρ k c) :
    ObsKit.CallWalk ρ k c errB wErrB.S0 execErrorNewLabel afterErrB.i :=
  fun hA hin K ↦ hp.walk hA hin wErrB ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ K st1 hm hpc, trivial⟩

theorem walkAfterErrB (hp : On ρ k c) :
    ObsKit.JumpWalk ρ k c afterErrB wAfterErrB.S0 exitErrB.i :=
  fun hA hin K ↦ hp.walk hA hin wAfterErrB ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm, _, hpc⟩ ↦ K st3 hm hpc, trivial⟩

/-! ## The loop's head -/

/-- **At the loop's head on entry** (the cut `headO`) with the machine stepped to `s1`, the
logarithm `D.n` (ghosts `18`, `19`), `ndigits` (35), `st` (36), the mask (37) and the bits' base
(49): `Body.HeadAt` at `j = 0`. -/
theorem head_at (T : TCtx ρ k c y) {s1 : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {D : DL} (hdb : D.db = y.digitBits)
    (hB : At2 k c.m0 8 (Out c) NoH headO (PF XX fr s1 Q) g st) (hN : NF D.n g)
    (hn : D.n < 2 ^ 128) (h35 : g 35 = BitVec.ofNat 64 D.nd) (hnd : D.nd < 2 ^ 32)
    (h36 : g 36 = BitVec.ofNat 64 D.st) (hst : D.st < 2 ^ 32)
    (h37 : g 37 = BitVec.ofNat 64 (maskV D.db)) (h49 : g 49 = BitVec.ofNat 64 D.bb)
    (hbb : D.bb < 2 ^ 32) :
    HeadAt k c s1 D 0 st := by
  have H := T.H.toHFrame
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hB.p
  have ho := ObsKit.ogh hg
  have hreg := regions_rs (k := k) (B := headO) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (headO.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1 : (headO.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hb0 : (headO.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have hb1 : (headO.envAt k g st.data).base 1 = c.sa := Env.base_eq h1
  have hE := exit_endG (kept := kept) H hB h0 (by decide)
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; decide) hdf
    (fun _ hd hp ↦ ObsKit.dirty_fw H dirty_ok h0 h1 hd hp)
  have word : ∀ (o j x : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ headO.words → (g j).toNat = x →
      8 ≤ o → o ≤ 2800 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 (o - 8)) 8 x :=
    fun o j x hw hx ho1 ho2 ↦ by
      have := cut_word hB hw (x := x) hx (by rw [← hx]; exact lt_of_lt_of_eq (g j).isLt (by decide))
      rwa [hb0, sub8_add _ o (by omega)] at this
  have hseg := cut_word hB (r := 0) (off := 8) (n := 8) (v := .ptr 1 0) (by decide)
    (x := c.sa.toNat)
    (by
      show ((headO.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (lt_of_lt_of_eq c.sa.isLt (by decide))
  rw [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at hseg
  have hn1 : D.n / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hn)
  have kw := fun {o n v : Nat} (hon : o + n ≤ 2800) (hav : ∀ r ∈ fwRs, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
      (hv : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) ↦
    SegWalk.PieceFrame.kept_fw H hE.keep fr_ok hon hav hv
  have hq : ∀ i < hintBytes, st.data.dmem.get? (c.q + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.q + BitVec.ofNat 64 i) := fun i hi ↦
    Body.hint_sameH H T.H.hint (B := headO) (rest := []) rfl hdirty hB hg.base hg.sa hi
  exact
    { pc := hB.pc
      rsp := hE.rsp
      df := hdf
      rbp := hB.m.regs .rbp (.lit 0) (by decide)
      r15 := hE.saved .r15 (by simp [kept])
      segW := hseg
      ndW := word 512 35 D.nd (by decide) (by rw [h35]; exact toNat_ofNat_lt (by omega))
        (by decide) (by decide)
      bbW := word 56 49 D.bb (by decide) (by rw [h49]; exact toNat_ofNat_lt (by omega))
        (by decide) (by decide)
      stW := word 168 36 D.st (by decide) (by rw [h36]; exact toNat_ofNat_lt (by omega))
        (by decide) (by decide)
      n0 := word 32 18 _ (by decide) hN.1 (by decide) (by decide)
      n1 := word 152 19 _ (by decide) hN.2 (by decide) (by decide)
      maskW := word 792 37 _ (by decide)
        (by rw [h37]; exact toNat_ofNat_lt (Body.maskV_lt _)) (by decide) (by decide)
      hintW := word 40 50 _ (by decide) (by rw [ho.q]) (by decide) (by decide)
      c27 := ⟨kw (o := 96) (by decide) (by decide) T.H.locals.c27.1,
        kw (o := 104) (by decide) (by decide) T.H.locals.c27.2⟩
      dbW := by rw [hdb]; exact Body.hint_word (o := 16) (by decide) hq (TCtx'.w16 T)
      keep := hE.keep
      step := ⟨σ2, h2, tb2, hs.mono fun _ h ↦ ObsKit.wp_W H (PutKit.frIn_of (X := XX) H fr_ok) h⟩ }

/-- **From the loop's head on entry**, `ndigits > 0` digits from `bb`, the machine `s1`, the
first digit's bit `st0`: the loop, then the next hint with the model's result. -/
theorem head_run (T : TCtx ρ k c y) {s1 : SegMem GPow} {Q : SegHdrs → Prop}
    (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1) {bb n st0 : Nat} (hbb : bb + y.ndigits ≤ maxCells)
    (hn0 : 0 < y.ndigits) (hn : n < 2 ^ 128) (hst : st0 < 2 ^ 32)
    (hres : RES = .ok (putEachSeg s1 bb (digitF ⟨y.ndigits, bb, st0, n, y.digitBits⟩) y.ndigits))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH headO (PF XX fr s1 Q) g st) (hN : NF n g)
    (h35 : g 35 = BitVec.ofNat 64 y.ndigits) (h36 : g 36 = BitVec.ofNat 64 st0)
    (h37 : g 37 = BitVec.ofNat 64 (maskV y.digitBits)) (h49 : g 49 = BitVec.ofNat 64 bb) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  have hnd := TCtx'.nd32 T
  have L : LCtx ρ k c s1 ⟨y.ndigits, bb, st0, n, y.digitBits⟩ :=
    ⟨T.hp, T.hO, T.hG, T.hSp, T.H.toHandlerPre, hsr, hnd, hbb, hst, hn, T.hdb, hr1⟩
  refine (Body.loop_run L hn0 (head_at T (D := ⟨y.ndigits, bb, st0, n, y.digitBits⟩) rfl hA hN hn
    h35 hnd h36 hst h37 h49 (show bb < 2 ^ 32 by unfold maxCells at hbb; omega))).monoR fun _ h ↦ ?_
  rcases h with h | h
  · exact .inl ⟨h.1, _, hres, h.2⟩
  · exact .inr (.inr h)

omit [Host] in
/-- The model's result at the bits' base `bb` and its machine `s2`. -/
theorem res_ok {n st0 bb : Nat} {s1 s2 : SegMem GPow}
    (hres : RES = afterSt c.fp y.dst y.ndigits y.digitBits n st0 s1)
    (hb : bitsBaseS (M := SegMem GPow) c.fp y.dst y.ndigits s1 = .ok (bb, s2)) :
    RES = .ok (putEachSeg s2 bb (digitF ⟨y.ndigits, bb, st0, n, y.digitBits⟩) y.ndigits) :=
  hres.trans (afterSt_ok hb)

/-- **At the next hint** with the machine stepped to `s'`, the model's result `s'`. -/
theorem next_end (T : TCtx ρ k c y) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k c.m0 8 (Out c) NoH exitNext (PF XX fr s' Q) g st) (hres : RES = .ok s')
    (hpc : st.pc = Host.addrOf (k + 250)) : Done ρ k c (fw c) RES st :=
  .inl ⟨hpc, s', hres, next_done T.H.toHFrame T.L.frIn rfl (by decide) (by decide) dirty_ok hB⟩

/-! ## The hint again after `heap_base` -/

/-- **From the hint read again after `heap_base`** (`reHB`), the heap's base `b` (ghost 49), the
machine `s''` after `heap_base`: the next hint, or the loop. -/
theorem reHB_run (T : TCtx ρ k c y) {s'' : SegMem GPow} (hsr : SegMem.SameRanges c.s s'') (hr1 : Room ρ s'' 1 1)
    {b n st0 : Nat} (hbb : b + y.ndigits ≤ maxCells) (hn : n < 2 ^ 128) (hst : st0 < 2 ^ 32)
    {s1 : SegMem GPow} (hres : RES = afterSt c.fp y.dst y.ndigits y.digitBits n st0 s1)
    (hb : bitsBaseS (M := SegMem GPow) c.fp y.dst y.ndigits s1 = .ok (b, s''))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH reHB (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧
      (NF n g ∧ g 24 = BitVec.ofNat 64 st0) ∧ g 49 = BitVec.ofNat 64 b) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  have hown := hsr.1
  obtain ⟨hP, ⟨hN, h24⟩, h49⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have hnd := TCtx'.nd32 T
  have h12 := hint_val T.H.toHandlerPre (B := reHB) rfl hdirty hA hg.base hg.sa ho.q (TCtx'.w12 T)
    (by decide)
  have h16 := hint_val T.H.toHandlerPre (B := reHB) rfl hdirty hA hg.base hg.sa ho.q
    (TCtx'.w16b T) (by decide)
  have hok := res_ok (st0 := st0) hres hb
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wD ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `ndigits = 0`: the next hint.
    have hz : zeroD.eval (reHB.envAt k g st.data) = true := hcd.1
    rw [zeroD_eval h12 hnd] at hz
    have h0 : y.ndigits = 0 := of_decide_eq_true hz
    have hB := frame_edge (B := exitNext) (σ := []) (P' := PF XX fr s'' fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := []) rfl (by decide)) ok_DX.1
      ok_DX.2 (by decide) hm hpc id
    refine .done _ (next_end T hB ?_ hpc)
    rw [hok, h0]
    rfl
  · -- The loop.
    have hz : zeroD.eval (reHB.envAt k g st.data) = false := hcd.1
    rw [zeroD_eval h12 hnd] at hz
    have hn0 : 0 < y.ndigits := Nat.pos_of_ne_zero (of_decide_eq_false hz)
    have hB := frame_edge (B := headO) (σ := σD) (P' := PF XX fr s'' fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := [35, 36, 37]) rfl (by decide))
      ok_DH.1 ok_DH.2 (by decide) hm hpc id
    refine head_run T hsr hr1 hbb hn0 hn hst hok hB
      ⟨by rw [gOf_nk (i := 18) rfl]; exact hN.1, by rw [gOf_nk (i := 19) rfl]; exact hN.2⟩
      h12 ?_ (maskS_eval h16 T.hdb) (by rw [gOf_nk (i := 49) rfl]; exact h49)
    show (Sym.un .trunc .W32 (.var 24)).eval (reHB.envAt k g st.data) = _
    exact ObsKit.trunc_ofNat h24 hst

/-! ## From the digits' base -/

/-- **From the digits' base** (`Start.AtB`), the logarithm `n`, the first digit's bit `st0`, the
machine `s1` after the start: the stack's run or `heap_base`, then the loop, the next hint or the
error exit 9580 (`ObsKit.bits_run`). -/
theorem bits_run (T : TCtx ρ k c y) {n st0 : Nat} {s1 : SegMem GPow}
    (hres : RES = afterSt c.fp y.dst y.ndigits y.digitBits n st0 s1)
    (hcore : SegMem.SameCore c.s s1) (hr1 : Room ρ s1 2 1) (hrows : s1.seg.rows = c.s.seg.rows) (hn : n < 2 ^ 128)
    (hst : st0 < 2 ^ 32) {st : MachineState} (hB : Start.AtB k c y n st0 s1 st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  have hsr := hcore.1
  have hown := hsr.1
  obtain ⟨g, hA⟩ := hB
  obtain ⟨hP, hN, h24⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have hfp : c.fp < 2 ^ 32 := T.H.locals.fpLt
  have hnd := TCtx'.nd32 T
  have hoff := TCtx'.off32 T
  have h12 := hint_val T.H.toHandlerPre (B := Start.bitsC) rfl hdirty hA hg.base hg.sa ho.q
    (TCtx'.w12 T) (by decide)
  have h16 := hint_val T.H.toHandlerPre (B := Start.bitsC) rfl hdirty hA hg.base hg.sa ho.q
    (TCtx'.w16b T) (by decide)
  have h24' := hint_val T.H.toHandlerPre (B := Start.bitsC) rfl hdirty hA hg.base hg.sa ho.q
    (TCtx'.w24 T) (by decide)
  have h28 := hint_val T.H.toHandlerPre (B := Start.bitsC) rfl hdirty hA hg.base hg.sa ho.q
    (TCtx'.w28 T) (by decide)
  have h55 : (Start.bitsC.envAt k g st.data).vars 55 = BitVec.ofNat 64 c.fp := ho.fp
  have h36 : (Sym.un .trunc .W32 (.var 24)).eval (Start.bitsC.envAt k g st.data) =
      BitVec.ofNat 64 st0 := ObsKit.trunc_ofNat h24 hst
  refine ObsKit.bits_run T.hp.ok T.hp.full T.hp.hin T.hE T.H.toHandlerPre T.L errPath (walkErrB T.hp) (walkAfterErrB T.hp)
    (by decide) (by decide) ⟨rfl, rfl, rfl⟩ rfl (restA := [(50, 40)]) rfl rfl ok_BE.1 ok_BE.2
    (by decide) ok_BC.1 ok_BC.2 (fun _ h ↦ by cases h) (Z := exitNext) (Hd := headO) (C := afterHB)
    (tC := tagD) (rC := runD) (zC := zeroD) (cC := cellD)
    (fun hA hin k0 k1 k2 k3 k4 ↦ T.hp.walk hA hin wB ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k0 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k1 st' hm hcd.1 hcd.2.1 hcd.2.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 st' hm hcd.1 hcd.2.1 hcd.2.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k3 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k4 st' hm hcd.1 hcd.2.1 hpc, trivial⟩)
    (fun _ h ↦ h) hown hrows (fun _ hb ↦ hres.trans (afterSt_err hb)) hA (On.hintC hg ho.q T.hp rfl (by decide) _) (fun h ↦ h.1)
    (tagD_eval h24' (TCtx'.tag32 T)) (runD_eval h55 h28 h12 (by omega)) (zeroD_eval h12 hnd)
    (cellD_eval h55 h28 (by omega)) ?_ ?_ ?_
  · -- `ndigits = 0` on the stack: the next hint.
    intro b hb h0 hbb st' hm hpc
    have hB := frame_edge (B := exitNext) (σ := []) (P' := PF XX fr s1 fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := []) rfl (by decide)) ok_BX.1
      ok_BX.2 (by decide) hm hpc id
    refine .done _ (next_end T hB ?_ hpc)
    rw [res_ok (st0 := st0) hres (by rw [hb]; exact bits_stack_ok hbb), h0]
    rfl
  · -- The stack's run: the loop.
    intro b hb hn0 hbb st' hm hpc
    have hB := frame_edge (B := headO) (σ := σH) (P' := PF XX fr s1 fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := [35, 36, 37, 49]) rfl (by decide))
      ok_BH.1 ok_BH.2 (by decide) hm hpc id
    have hok := res_ok (st0 := st0) hres (by rw [hb]; exact bits_stack_ok hbb)
    have h28b : (Start.bitsC.envAt k g st.data).load 2 28 4 = BitVec.ofNat 64 b := by
      rw [h28, hb]; rfl
    refine head_run T hsr (hr1.mono (by decide) (by decide)) hbb hn0 hn hst hok hB
      ⟨by rw [gOf_nk (i := 18) rfl]; exact hN.1, by rw [gOf_nk (i := 19) rfl]; exact hN.2⟩
      h12 h36 (maskS_eval h16 T.hdb) (offD_eval h55 h28b)
  · -- `heap_base`.
    intro q hq hq' st1 hm hpc
    have hq28 : (Start.bitsC.envAt k g st.data).load 2 28 4 = BitVec.ofNat 64 q := by
      rw [h28, hq]; rfl
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_HB
    refine (heapBase_leaf T.hp.ok T.hp.full T.hp.hin (B := afterHB) (cell := c.fp + q) T.hHB T.L (restA := [(50, 40)]) rfl
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hP hown hsr (T.hcs.core hcore) (hr1.mono (by decide) (by decide)) (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q)
      ⟨104, by decide, by decide⟩ (lookup_none (ks := [35]) rfl (by decide)) hok hlim hcov hrsp
      hrdi hrsi hrdx ?_ hm hpc
      (R := fun g' ↦ (NF n g' ∧ g' 24 = BitVec.ofNat 64 st0) ∧
        g' 35 = BitVec.ofNat 64 y.ndigits)
      fun d2 ↦ ⟨⟨⟨by rw [ObsKit.gC_hb (by decide) (by decide) rfl]; exact hN.1,
        by rw [ObsKit.gC_hb (by decide) (by decide) rfl]; exact hN.2⟩,
        by rw [ObsKit.gC_hb (by decide) (by decide) rfl]; exact h24⟩, h12⟩).bindR
      fun st2 h2 ↦ ?_
    · have hq2 : c.fp + q < 268435456 := hq'
      rw [offD_eval h55 hq28, BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    · rcases h2 with h2 | h2
      · have hres' : ∀ f, bitsBaseS (M := SegMem GPow) c.fp (.heap q) y.ndigits s1 = .error f →
            RES = .error f := fun f hb ↦ hres.trans (afterSt_err (by rw [hq]; exact hb))
        exact ObsKit.afterHB_runL T.hp.ok T.hp.full T.hp.hin T.hE T.H.toHandlerPre T.L errPath (walkErrB T.hp)
          (walkAfterErrB T.hp) (by decide) (by decide) rfl rfl ⟨rfl, rfl, rfl⟩ rfl
          ⟨rfl, rfl, rfl⟩ rfl rfl ok_CErr.1 ok_CErr.2 (by decide) ok_CRun.1 ok_CRun.2 (by decide)
          ok_CR.1 ok_CR.2 (by decide) (rC := runHC 35)
          (fun hA hin k0 k1 k2 ↦ T.hp.walk hA hin wC ⟨trivial, trivial, trivial, trivial⟩
            ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k0 st' hm hcd.1 hpc,
              fun st' ⟨hm, hcd, hpc⟩ ↦ k1 st' hm hcd.1 hcd.2.1 hpc,
              fun st' ⟨hm, hcd, hpc⟩ ↦ k2 st' hm hcd.1 hcd.2.1 hpc, trivial⟩)
          (fun _ h ↦ h) hq' hnd (fun _ _ _ ↦ rfl) hown hrows hres'
          (RR := fun g' ↦ NF n g' ∧ g' 24 = BitVec.ofNat 64 st0)
          (fun _ _ he ⟨⟨h18, h19⟩, h24⟩ ↦ ⟨⟨by rw [he 18 (by decide)]; exact h18,
            by rw [he 19 (by decide)]; exact h19⟩, by rw [he 24 (by decide)]; exact h24⟩)
          (fun b s'' _ _ hb _ _ hle hB ↦
            reHB_run T (hsr.trans (bitsBaseS_ranges hb)) (hr1.bitsBase hb) hle hn hst hres (by rw [hq]; exact hb) hB) h2
      · exact .done _ (.inr (.inr h2))

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits
