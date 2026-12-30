module

public import ProverX64V3Clmul.Execute.SegWalk.BitsRoom
public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Cell
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Model
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), from the observe done to the loop

From the observe done (`obs`, the word in ghosts `24` to `26`): the hint read again (`hintT`),
the bits' base of `nbits = pos.saturating_add(count)` cells (`bitsBaseS`): a stack run past
`MAX_CELLS` or a heap pointer's cell past it (`errB`, `OutOfMemory`), `heap_base` and its result
(`ObsKit.afterHB_runL`); the error exit 9580 on a fault; else `count` (`cnt`): `0`, the next hint
with the model's result; else the windows' loop's head (`headO`, continued by `kLoop`).

- `TCtx`: the handler's facts past the value's cell;
- `satS_eval`, `runT_eval`, `tagT_eval`, `cellH_eval`, `cntZ_eval`: the code's tests;
- `cnt_run`, `reHB_run`, `hintT_run`, `obs_run`: from each cut, the handler's end (`Done`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt wordAt_lt ult_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre hintF_leaf lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OW OD so sl so_seg_own observe_fst)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done next_done hint_val gOf_nk frame_edge PHB
  heapBase_leaf bitsTag bitsOff bits_stack_ok bits_stack_err bits_heap_cell_err)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open LeanVM.Parameters (E g ofK)

@[expose] public section

/-- **The handler's facts past the value's cell**: its code placed, its callees' contracts, the
hint's fields, the cell below `MAX_CELLS`. -/
structure TCtx [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (value : Nat) (dest : Exec.BitsDest)
    (pos start width count : Nat) : Prop where
  hp : On ρ k c
  hE : ExecErrorNewE ρ c.rt c.S
  hO : OverE ρ c.rt c.S
  hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    c.rt c.S
  hSp : SpreadE ρ c.rt c.S
  hHB : HeapBaseE ρ c.rt c.S
  hcs : CacheSound c.s
  H : ObsKit.OPre c 32 (fs value dest pos start width count)
  ht : c.fp + value < maxCells
  /-- Room for the value's look, a heap pointer's, and one event more. -/
  hroom : Room ρ c.s 3 1

/-- The windows' words, `g^window(i)` of the observed word. -/
def winF (w : E) (start width : Nat) (i : Nat) : E :=
  ofK (g ^ ProverAsm.Model.Execute.window w start width i)

/-- The run's end test, `fp + off + nbits` past `MAX_CELLS` (`ja`). -/
abbrev runT : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 offS (.un .trunc .W32 satS)) (.lit 268435456)).not.and
    (SBool.cmp .eq .W64 (.bin .add .W64 offS (.un .trunc .W32 satS)) (.lit 268435456)).not

/-- The destination's tag test (`cmpl $1, 24(%rcx)`). -/
abbrev tagT : SBool := (SBool.cmp .eq .W32 (.load 2 24 4) (.lit 1)).not

/-- The heap pointer's cell past `MAX_CELLS` (`jae`). -/
abbrev cellH : SBool := (SBool.cmp .ult .W64 offS (.lit 268435456)).not

/-- `count = 0` (`testl %esi, %esi`). -/
abbrev cntZ : SBool := SBool.cmp .eq .W32 (.bin .and .W32 (.var 36) (.var 36)) (.lit 0)

/-- The heap run's end test as the code computes it: `base + nbits`, `nbits` truncated. -/
abbrev runHT : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.un (.bytes 4 4) .W64 (.var 27))
      (.un .trunc .W32 (.var 35))) (.lit 268435456)).not.and
    (SBool.cmp .eq .W64 (.bin .add .W64 (.un (.bytes 4 4) .W64 (.var 27))
      (.un .trunc .W32 (.var 35))) (.lit 268435456)).not

end

/-! ## The tests -/

public section

variable [Kraken.Labels] {env : Env}

/-- **`count.saturating_add(pos)`**, `u32`s. -/
theorem satS_eval {n p : Nat} (h20 : env.load 2 20 4 = BitVec.ofNat 64 n)
    (h8 : env.load 2 8 4 = BitVec.ofNat 64 p) (hn : n < 2 ^ 32) (hp : p < 2 ^ 32) :
    satS.eval env = BitVec.ofNat 64 (min (p + n) (2 ^ 32 - 1)) := by
  show (if CmpOp.apply .addC .W32 (env.load 2 20 4) (env.load 2 8 4) then BitVec.ofNat 64 4294967295
    else BinOp.apply .add .W32 (env.load 2 20 4) (env.load 2 8 4)) = _
  rw [h20, h8]
  have hc : CmpOp.apply .addC .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 p) =
      decide (2 ^ 32 ≤ n + p) := by
    simp only [CmpOp.apply, ObsKit.low32_ofNat, BitVec.unsigned, BitVec.toNat_add,
      BitVec.toNat_ofNat, Width.bits, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hp]
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, decide_eq_true_iff]
    push_cast
    omega
  rw [hc]
  by_cases h : 2 ^ 32 ≤ n + p
  · simp only [h, decide_true, ↓reduceIte]
    rw [Nat.min_eq_right (by omega)]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.min_eq_left (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega

/-- **The destination's offset** `fp + off`. -/
theorem offS_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h28 : env.load 2 28 4 = BitVec.ofNat 64 b) : offS.eval env = BitVec.ofNat 64 (a + b) := by
  show BinOp.apply .add .W64 (env.vars 55) (env.load 2 28 4) = _
  rw [h55, h28, ObsKit.add64]

/-- **The run past `MAX_CELLS`**, `fp + off + nbits`. -/
theorem runT_eval {a b nb : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h28 : env.load 2 28 4 = BitVec.ofNat 64 b) (hs : satS.eval env = BitVec.ofNat 64 nb)
    (hnb : nb < 2 ^ 32) (hab : a + b < 2 ^ 33) :
    runT.eval env = decide (maxCells < a + b + nb) := by
  have ht := ObsKit.trunc_ofNat hs hnb
  show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (offS.eval env)
      ((Sym.un .trunc .W32 satS).eval env)) (BitVec.ofNat 64 268435456) &&
    !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (offS.eval env)
      ((Sym.un .trunc .W32 satS).eval env)) (BitVec.ofNat 64 268435456)) = _
  rw [offS_eval h55 h28, ht, ObsKit.add64]
  exact ObsKit.past_eval (by omega)

/-- **The destination's tag** is `1` (a heap). -/
theorem tagT_eval {t : Nat} (h : env.load 2 24 4 = BitVec.ofNat 64 t) (ht : t < 2 ^ 32) :
    tagT.eval env = !decide (t = 1) := by
  simp only [SBool.eval, Sym.eval, h]
  rw [ObsKit.eq32 (ObsKit.low32_ofNat _) (ObsKit.low32_ofNat _) ht (by decide)]

/-- **The heap pointer's cell past `MAX_CELLS`.** -/
theorem cellH_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h28 : env.load 2 28 4 = BitVec.ofNat 64 b) (hab : a + b < 2 ^ 64) :
    cellH.eval env = !decide (a + b < maxCells) := by
  show (!CmpOp.apply .ult .W64 (offS.eval env) (BitVec.ofNat 64 268435456)) = _
  rw [offS_eval h55 h28, ult_ofNat hab (by decide)]
  rfl

/-- **`count = 0`** (ghost 36, a `u32`). -/
theorem cntZ_eval {n : Nat} (h : env.vars 36 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    cntZ.eval env = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, h, BinOp.apply, CmpOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_self]
  omega

/-- **The heap run's test** is `ObsKit.runHC 35` for a `u32` in ghost 35. -/
theorem runHT_eq {nb : Nat} (h35 : env.vars 35 = BitVec.ofNat 64 nb) (hnb : nb < 2 ^ 32) :
    runHT.eval env = (ObsKit.runHC 35).eval env := by
  have ht : (Sym.un .trunc .W32 (.var 35)).eval env = env.vars 35 :=
    (ObsKit.trunc_ofNat (s := .var 35) h35 hnb).trans h35.symm
  simp only [ObsKit.runHC, ObsKit.runH, SBool.eval]
  rw [show (Sym.bin .add .W64 (.un (.bytes 4 4) .W64 (.var 27)) (.un .trunc .W32 (.var 35))).eval
      env = (Sym.bin .add .W64 (.un (.bytes 4 4) .W64 (.var 27)) (.var 35)).eval env by
    show BinOp.apply .add .W64 _ ((Sym.un .trunc .W32 (.var 35)).eval env) = _
    rw [ht]; rfl]

end

/-! ## The bits' fault: the error exit 9580 -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value pos start width count : Nat} {dest : Exec.BitsDest}

local notation "XX" => X c value dest pos start width count
local notation "RES" => windowsExpM c.fp value dest pos start width count c.s

omit [Host] in
/-- The bits' fault's cuts and checks (`ObsKit.ErrPath`). -/
theorem errPath : ObsKit.ErrPath errB afterErrB exitErrB wErrB.S0 wAfterErrB.S0 limErrB fwRs :=
  ⟨rfl, rfl, rfl, ok_errB.1, ok_errB.2.1, by decide, ok_errB.2.2.1, ok_errB.2.2.2.1,
    ok_errB.2.2.2.2.1, ok_errB.2.2.2.2.2.1, ok_errB.2.2.2.2.2.2.1, ok_errB.2.2.2.2.2.2.2, rfl, rfl,
    rfl, ok_afterErrB.1, ok_afterErrB.2, rfl, rfl, rfl, rfl, rfl, dirty_ok⟩

theorem walkErrB (hp : On ρ k c) :
    ObsKit.CallWalk ρ k c errB wErrB.S0 execErrorNewLabel afterErrB.i :=
  fun hA hin K ↦ hp.walk hA hin wErrB ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ K st1 hm hpc, trivial⟩

theorem walkAfterErrB (hp : On ρ k c) :
    ObsKit.JumpWalk ρ k c afterErrB wAfterErrB.S0 exitErrB.i :=
  fun hA hin K ↦ hp.walk hA hin wAfterErrB ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm, _, hpc⟩ ↦ K st3 hm hpc, trivial⟩

omit [Host] in
theorem limBB_ok : ∀ q ∈ limBB, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr := by decide +kernel

omit [Host] in
theorem limHBE_ok : ∀ q ∈ limHBE, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr := by decide +kernel

omit [Host] in
theorem limX_ok : ∀ q ∈ limX, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr := by decide +kernel

omit [Host] in
theorem limH_ok : ∀ q ∈ limH, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr := by decide +kernel

omit [Host] in
theorem hdirty : ∀ x ∈ dirtyRs, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272) := by
  decide

omit [Host] in
theorem so_rows : (so XX).seg.rows = c.s.seg.rows :=
  (Arith.Back.keeps_observe c.s (c.fp + value)).rows

omit [Host] in
/-- The observe's word is the slot's cell's. -/
theorem word_eq : (c.s.observe (c.fp + value)).1.word = (sl XX).1.word := by
  rw [show (c.s.observe (c.fp + value)).1 = (sl XX).1 from observe_fst (X := XX)]

namespace TCtx

variable (T : TCtx ρ k c value dest pos start width count)
include T

theorem field {o v : Nat} (h : (o, 4, v) ∈ fs value dest pos start width count) :
    WordAt c.m0.dmem (c.q + BitVec.ofNat 64 o) 4 v := (T.H.fields _ h).1

theorem lt32 {o v : Nat} (h : (o, 4, v) ∈ fs value dest pos start width count) : v < 2 ^ 32 := by
  have := wordAt_lt (T.field h); simpa using this

/-- The copy's facts, no aligned frame words. -/
theorem L : LPre XX fr [] := { lpre T.H T.ht with osOk := by simp }

end TCtx

/-- **The loop's continuation**: from the windows' loop's head on entry (`headO`), the bits' base
`bb` and the machine `s1` after it, the model's result the loop's writes, the handler's end. -/
@[expose] def LoopK (ρ : RunCfg) (k : Nat) (c : HCtx) (value : Nat) (dest : Exec.BitsDest)
    (pos start width count : Nat) : Prop :=
  ∀ (bb : Nat) (s1 : SegMem GPow),
    windowsExpM c.fp value dest pos start width count c.s =
      .ok (putEachSeg s1 (bb + pos) (winF (sl (X c value dest pos start width count)).1.word start width) count) →
    SegMem.SameRanges c.s s1 → Room ρ s1 1 1 → bb + pos + count ≤ maxCells → 0 < count →
    ∀ (g : Nat → BitVec 64) (st : MachineState),
      At2 k c.m0 8 (Out c) NoH headO (fun g m ↦ PF (X c value dest pos start width count) fr s1 (fun _ ↦ True) g m ∧ OW (X c value dest pos start width count) g ∧
        g 49 = BitVec.ofNat 64 bb ∧ g 36 = BitVec.ofNat 64 count) g st →
      Eventually ρ.tr (Done ρ k c (fw c) (windowsExpM c.fp value dest pos start width count c.s)) st

/-! ## `count` -/

/-- **From `cnt`** (`count` in ghost 36, the bits' base `bb` in ghost 49): `count = 0`, the next
hint; else the loop's head. -/
theorem cnt_run (T : TCtx ρ k c value dest pos start width count) (kL : LoopK ρ k c value dest pos start width count)
    {s1 : SegMem GPow} (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1) {bb : Nat}
    (hbb : bb + pos + count ≤ maxCells)
    (hres : RES = .ok (putEachSeg s1 (bb + pos) (winF (sl XX).1.word start width) count))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cnt (fun g m ↦ PF XX fr s1 (fun _ ↦ True) g m ∧ OW XX g ∧
      g 49 = BitVec.ofNat 64 bb ∧ g 36 = BitVec.ofNat 64 count) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hP, hw, h49, h36⟩ := hA.p
  have hown := hsr.1
  have hz := cntZ_eval (env := cnt.envAt k g st.data) h36 (T.lt32 (o := 20) (v := count) (by simp [fs]))
  refine T.hp.walk hA (run_cut T.hp hA.p) wCnt ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `count = 0`: the next hint.
    have h : cntZ.eval (cnt.envAt k g st.data) = true := hcd.1
    rw [hz] at h
    have h0 : count = 0 := of_decide_eq_true h
    have hB := frame_edge (B := exitNext) (σ := []) (P' := PF XX fr s1 fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := []) rfl (by decide)) ok_cntX.1
      ok_cntX.2 limX_ok hm hpc id
    refine .done _ (.inl ⟨hpc, s1, ?_, next_done T.H.toHFrame T.L.frIn rfl (by decide) (by decide)
      dirty_ok hB⟩)
    rw [hres, h0]
    rfl
  · -- The loop.
    have h : cntZ.eval (cnt.envAt k g st.data) = false := hcd.1
    rw [hz] at h
    have hn0 : 0 < count := Nat.pos_of_ne_zero (of_decide_eq_false h)
    exact kL bb s1 hres hsr hr1 hbb hn0 _ _ (frame_edge (B := headO) (σ := [])
      (P' := fun g m ↦ PF XX fr s1 (fun _ ↦ True) g m ∧ OW XX g ∧
        g 49 = BitVec.ofNat 64 bb ∧ g 36 = BitVec.ofNat 64 count) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := []) rfl (by decide)) ok_cntH.1
      ok_cntH.2 limH_ok hm hpc fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl,
        by rw [gOf_nk rfl]; exact h49, by rw [gOf_nk rfl]; exact h36⟩)

/-! ## The hint again after `heap_base` -/

/-- **From the hint read again after `heap_base`** (`reHB`), the heap's base `b` (ghost 49):
`count`, then `cnt_run`. -/
theorem reHB_run (T : TCtx ρ k c value dest pos start width count) (kL : LoopK ρ k c value dest pos start width count)
    {s'' : SegMem GPow} (hsr : SegMem.SameRanges c.s s'') (hr1 : Room ρ s'' 1 1) {b : Nat}
    (hbb : b + pos + count ≤ maxCells)
    (hres : RES = .ok (putEachSeg s'' (b + pos) (winF (sl XX).1.word start width) count))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH reHB (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ OW XX g ∧
      g 49 = BitVec.ofNat 64 b) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hP, hw, h49⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have h20 := hint_val T.H.toHandlerPre (B := reHB) rfl hdirty hA hg.base hg.sa ho.q
    (T.field (o := 20) (v := count) (by simp [fs])) (by decide)
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wReHB ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact cnt_run T kL hsr hr1 hbb hres (frame_edge (B := cnt) (σ := [(36, .load 2 20 4)])
    (P' := fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ OW XX g ∧
      g 49 = BitVec.ofNat 64 b ∧ g 36 = BitVec.ofNat 64 count) T.L rfl rfl
    ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hsr.1 (lookup_none (ks := [36]) rfl (by decide)) ok_reCnt.1
    (by rw [List.append_nil]; exact ok_reCnt.2) (fun _ h ↦ by cases h) hm hpc
    fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl, by rw [gOf_nk rfl]; exact h49, h20⟩)

/-! ## The destination's tests -/

/-- `nbits`, the run's length: `pos.saturating_add(count)`. -/
abbrev nbOf (pos count : Nat) : Nat := min (pos + count) (2 ^ 32 - 1)

omit [Host] in
/-- A run of `nbOf pos count` cells from `bb` below `MAX_CELLS` holds the windows' cells. -/
theorem run_le {bb : Nat} (h : bb + nbOf pos count ≤ maxCells) : bb + pos + count ≤ maxCells := by
  unfold nbOf at h
  unfold maxCells at h ⊢
  omega

/-- **From the hint read again after the observe** (`hintT`): the bits' base, then `count` or the
error exit 9580. -/
theorem hintT_run (T : TCtx ρ k c value dest pos start width count) (kL : LoopK ρ k c value dest pos start width count)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hintT (OD XX fr) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hP, hw⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have hfp : c.fp < 2 ^ 32 := T.H.locals.fpLt
  have hv := fun {o v : Nat} (h : (o, 4, v) ∈ fs value dest pos start width count) (ho' : o + 4 ≤ 40) ↦
    hint_val T.H.toHandlerPre (B := hintT) rfl hdirty hA hg.base hg.sa ho.q (T.field h) ho'
  have h8 := hv (o := 8) (v := pos) (by simp [fs]) (by decide)
  have h20 := hv (o := 20) (v := count) (by simp [fs]) (by decide)
  have h24 := hv (o := 24) (v := bitsTag dest) (by simp [fs]) (by decide)
  have h28 := hv (o := 28) (v := bitsOff dest) (by simp [fs]) (by decide)
  have hpos := T.lt32 (o := 8) (v := pos) (by simp [fs])
  have hcnt := T.lt32 (o := 20) (v := count) (by simp [fs])
  have htag := T.lt32 (o := 24) (v := bitsTag dest) (by simp [fs])
  have hoff := T.lt32 (o := 28) (v := bitsOff dest) (by simp [fs])
  have h55 : (hintT.envAt k g st.data).vars 55 = BitVec.ofNat 64 c.fp := ho.fp
  have hs := satS_eval (env := hintT.envAt k g st.data) h20 h8 hcnt hpos
  have hnb : nbOf pos count < 2 ^ 32 := by unfold nbOf; omega
  have hrun := runT_eval h55 h28 hs hnb (by omega)
  have htg := tagT_eval h24 htag
  have hcell := cellH_eval h55 h28 (by omega)
  have hres : ∀ f, bitsBaseS (M := SegMem GPow) c.fp dest (nbOf pos count) (so XX) = .error f →
      RES = .error f := fun _ hb ↦ we_bits_err T.ht hb
  have hok : ∀ bb s1, bitsBaseS (M := SegMem GPow) c.fp dest (nbOf pos count) (so XX) =
      .ok (bb, s1) →
      RES = .ok (putEachSeg s1 (bb + pos) (winF (sl XX).1.word start width) count) := by
    intro bb s1 hb
    rw [we_ok (s := c.s) T.ht hb, word_eq]
    rfl
  -- To `errB` with `OutOfMemory`.
  have toErr : ∀ {f : Fault}, bitsBaseS (M := SegMem GPow) c.fp dest (nbOf pos count) (so XX) =
      .error f → ∀ {S : SState} {lim : List (Nat × Nat × Nat)} {st' : MachineState},
      edgeOk2 ObsKit.σOom hintT errB 2 S lim = true →
      (hintT.dirty ++ lim).all (covered ObsKit.σOom [] hintT errB) = true →
      (∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr) →
      Match (hintT.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + errB.i) →
      Eventually ρ.tr (Done ρ k c (fw c) RES) st' :=
    fun {f} hb {S lim st'} hok hcov hlim hm hpc ↦
      ObsKit.errB_done T.hp.ok T.hp.full T.hp.hin T.hE T.H.toPieceCore T.L errPath (walkErrB T.hp) (walkAfterErrB T.hp)
        (by decide) (by decide) so_seg_own so_rows (hres f hb) (by decide) (by decide)
        (frame_edge (B := errB) (σ := ObsKit.σOom) (P' := fun g m ↦
          PF XX fr (so XX) (fun _ ↦ True) g m ∧ (g 49).toNat % 2 ^ 32 = 6) T.L
          (restA := [(50, 32)]) rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
          (lookup_none (ks := [49]) rfl (by decide)) hok hcov hlim hm hpc
          fun h ↦ ⟨h, ObsKit.oom49⟩)
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wHintT ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- A stack run past `MAX_CELLS`.
    have hr : runT.eval (hintT.envAt k g st.data) = true := hcd.1
    have ht : tagT.eval (hintT.envAt k g st.data) = true := hcd.2.1
    rw [hrun] at hr
    rw [htg] at ht
    cases dest with
    | heap q => exact absurd ht (by simp [bitsTag])
    | stack b =>
      exact toErr (bits_stack_err (of_decide_eq_true hr)) ok_hintTErr.1 ok_hintTErr.2.2 limBB_ok
        hm hpc
  · -- The stack's run: `count`.
    have hr : runT.eval (hintT.envAt k g st.data) = false := hcd.1
    have ht : tagT.eval (hintT.envAt k g st.data) = true := hcd.2.1
    rw [hrun] at hr
    rw [htg] at ht
    cases dest with
    | heap q => exact absurd ht (by simp [bitsTag])
    | stack b =>
      have hbb : c.fp + b + nbOf pos count ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false hr)
      have h49 : gOf σCnt (hintT.envAt k g st.data) 49 = BitVec.ofNat 64 (c.fp + b) :=
        offS_eval h55 h28
      exact cnt_run T kL soAt_ranges (T.hroom.look.mono (by decide) (by decide)) (run_le hbb) (hok _ _ (bits_stack_ok hbb))
        (frame_edge (B := cnt) (σ := σCnt) (P' := fun g m ↦
          PF (X c value (.stack b) pos start width count) fr
            (so (X c value (.stack b) pos start width count)) (fun _ ↦ True) g m ∧
          OW (X c value (.stack b) pos start width count) g ∧
          g 49 = BitVec.ofNat 64 (c.fp + b) ∧ g 36 = BitVec.ofNat 64 count) T.L
          (restA := [(50, 32)]) rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
          (lookup_none (ks := [36, 49]) rfl (by decide)) ok_hintTCnt.1 ok_hintTCnt.2 limBB_ok
          hm hpc fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl, h49, h20⟩)
  · -- The heap pointer's cell past `MAX_CELLS`.
    have hc : cellH.eval (hintT.envAt k g st.data) = true := hcd.1
    have ht : tagT.eval (hintT.envAt k g st.data) = false := hcd.2.1
    rw [hcell] at hc
    rw [htg] at ht
    cases dest with
    | stack b => exact absurd ht (by simp [bitsTag])
    | heap q =>
      have hge : maxCells ≤ c.fp + q := by
        simp only [bitsOff, Bool.not_eq_true'] at hc
        exact Nat.le_of_not_lt (of_decide_eq_false hc)
      exact toErr (bits_heap_cell_err hge) ok_hintTErr.2.1
        (by rw [List.append_nil]; have := ok_hintTErr.2.2; rw [List.all_append, Bool.and_eq_true] at this; exact this.1) (fun _ h ↦ by cases h)
        hm hpc
  · -- `heap_base`.
    have hc : cellH.eval (hintT.envAt k g st.data) = false := hcd.1
    have ht : tagT.eval (hintT.envAt k g st.data) = false := hcd.2.1
    rw [hcell] at hc
    rw [htg] at ht
    cases dest with
    | stack b => exact absurd ht (by simp [bitsTag])
    | heap q =>
      have hq : c.fp + q < maxCells := by
        simp only [bitsOff, Bool.not_eq_false'] at hc
        exact of_decide_eq_true hc
      obtain ⟨hok', hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_hintTHB
      have h35 : ∀ d2, gC σHB [] ObsKit.resHB (hintT.envAt k g st.data) d2 35 =
          BitVec.ofNat 64 (nbOf pos count) := fun d2 ↦ by
        rw [← hs]; rfl
      have hOW : ∀ d2, OW (X c value (.heap q) pos start width count)
          (gC σHB [] ObsKit.resHB (hintT.envAt k g st.data) d2) := fun d2 ↦
        hw.of_eq (ObsKit.gC_hb (by decide) (by decide) rfl)
          (ObsKit.gC_hb (by decide) (by decide) rfl) (ObsKit.gC_hb (by decide) (by decide) rfl)
      refine (heapBase_leaf T.hp.ok T.hp.full T.hp.hin (B := afterHB) (cell := c.fp + q) T.hHB T.L (restA := [(50, 32)]) rfl
        rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hP so_seg_own soAt_ranges (T.hcs.core soAt_core) (T.hroom.look.mono (by decide) (by decide)) (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q)
        ⟨104, by decide, by decide⟩ (lookup_none (ks := [35]) rfl (by decide)) hok' hlim hcov hrsp
        hrdi hrsi hrdx ?_ hm hpc
        (R := fun g' ↦ OW (X c value (.heap q) pos start width count) g' ∧
          g' 35 = BitVec.ofNat 64 (nbOf pos count))
        fun d2 ↦ ⟨hOW d2, h35 d2⟩).bindR fun st2 h2 ↦ ?_
      · have hq' : c.fp + q < 268435456 := hq
        rw [offS_eval h55 h28, BitVec.toNat_setWidth, toNat_ofNat_lt (by simp only [bitsOff]; omega)]
        exact Nat.mod_eq_of_lt (by simp only [bitsOff]; omega)
      · rcases h2 with h2 | h2
        · exact ObsKit.afterHB_runL T.hp.ok T.hp.full T.hp.hin T.hE T.H.toHandlerPre T.L errPath (walkErrB T.hp)
            (walkAfterErrB T.hp) (by decide) (by decide) rfl rfl ⟨rfl, rfl, rfl⟩ rfl
            ⟨rfl, rfl, rfl⟩ rfl rfl ok_HBErr.1 ok_HBErr.2 limHBE_ok ok_HBRun.1 ok_HBRun.2 limBB_ok
            ok_HBRe.1 ok_HBRe.2 limBB_ok
            (rC := runHT)
            (fun hA hin k0 k1 k2 ↦ T.hp.walk hA hin wAfterHB ⟨trivial, trivial, trivial, trivial⟩
              ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k0 st' hm hcd.1 hpc,
                fun st' ⟨hm, hcd, hpc⟩ ↦ k1 st' hm hcd.1 hcd.2.1 hpc,
                fun st' ⟨hm, hcd, hpc⟩ ↦ k2 st' hm hcd.1 hcd.2.1 hpc, trivial⟩)
            (fun _ h ↦ h) hq hnb (fun g' d h ↦ runHT_eq (env := afterHB.envAt k g' d) h hnb)
            so_seg_own so_rows (fun _ hb ↦ hres _ hb)
            (RR := OW (X c value (.heap q) pos start width count))
            (fun _ _ he hW ↦ hW.of_eq (he 24 (by decide)) (he 25 (by decide)) (he 26 (by decide)))
            (fun b s'' _ _ hb _ _ hle hB ↦ reHB_run T kL (soAt_ranges.trans (bitsBaseS_ranges hb)) (T.hroom.look.bitsBase hb) (run_le hle) (hok _ _ hb) hB) h2
        · exact .done _ (.inr (.inr h2))

/-! ## From the observe done -/

/-- **From the observe done** (`obs`): the hint again, then `hintT_run`. -/
theorem obs_run (T : TCtx ρ k c value dest pos start width count) (kL : LoopK ρ k c value dest pos start width count)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (OD XX fr) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hPF, hw⟩ := hA.p
  refine T.hp.walk hA (run_cut T.hp hA.p) wObs ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact hintT_run T kL (hintF_leaf (B := hintT) (σ := []) (j := 50) (n := 32) (P' := OD XX fr) T.L
    T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA
    (fun h ↦ h.1) so_seg_own (lookup_none (ks := []) rfl (by decide))
    (by rw [gOf_nk rfl]; exact (ObsKit.ogh hPF.1).q) ok_obsHintT.1
    (by rw [List.append_nil]; exact ok_obsHintT.2) (fun _ h ↦ by cases h) hm hpc
    fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs
