module

public import ProverX64V3Clmul.Execute.SegWalk.BitsRoom
public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Cell
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Model
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Front
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), past `bounded_dlog`: the bits' base

From the hint read again after `bounded_dlog` (`hintH`, the logarithm `n` at `48(%rsp)` and
`24(%rsp)`): the bits' base on the stack or through `heap_base` (`afterHB`, then the hint again at
`reHB`), to the loop's head (`headO`, `Body.HeadAt`, then `Body.loop_run`), the next hint when
`nbits = 0` (250), or the shared `ExecError::new` (`errB`, the fault's tag in ghost `49`) and the
error exit 9580.

The tests and the fault's path are `ObsKit.Front`'s (`bits_run`, `afterHB_run`), this handler's
cuts and walks their instances (`errPath`, `walkErrB`, `walkAfterErrB`).

- `TCtx`: the handler's facts past the value's cell: its code, its callees, the hint's fields, the
  cell below `MAX_CELLS`, `nbits < 81`;
- `head_at`, `head_run`: the head's `HeadAt`, then the loop to the next hint;
- `reHB_run`, `afterHB_run`, `hintH_run`: from the hint read again after `heap_base`, from
  `heap_base`'s return, from the hint read again after `bounded_dlog`: the handler's end (`Done`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt sub8_add)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre AtP KeptG regions_rs cut_word
  hintF_leaf lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (errExits kept putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OW OD so sl so_seg_own observe_fst)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done next_done hint_val gOf_nk frame_edge PHB
  heapBase_leaf tagC runC zeroC cellC tagC_eval runC_eval zeroC_eval cellC_eval offH_eval
  bitsTag bitsOff bits_stack_ok)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS heapBaseS inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open LeanVM.Parameters (K)

@[expose] public section

/-- **The handler's facts past the value's cell**: its code placed, its callees' contracts
the hint's fields, the cell below
`MAX_CELLS`, `nbits < 81` (the loop's bound). -/
structure TCtx [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (value : Nat) (bits : Exec.BitsDest) (nbits : Nat) :
    Prop where
  hp : On ρ k c
  hE : ExecErrorNewE ρ c.rt c.S
  hO : OverE ρ c.rt c.S
  hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    c.rt c.S
  hSp : SpreadE ρ c.rt c.S
  hHB : HeapBaseE ρ c.rt c.S
  hcs : CacheSound c.s
  hD : BoundedDlogE ρ c.rt c.S
  H : ObsKit.OPre c 24 (fs value bits nbits)
  ht : c.fp + value < maxCells
  hnb : nbits < 81
  /-- Room for the value's look, a heap pointer's, and one event more. -/
  hroom : Room ρ c.s 3 1

/-- **The logarithm's lanes** at `48(%rsp)` and `24(%rsp)`: ghosts `28`, `29`. -/
def NF (n : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 28).toNat = n % 2 ^ 64 ∧ (g 29).toNat = n / 2 ^ 64

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value nbits : Nat} {bits : Exec.BitsDest}

local notation "XX" => X c value bits nbits
local notation "RES" => bitDecomposeExpM c.fp value bits nbits c.s

/-! ## The hint's fields -/

namespace TCtx

variable (T : TCtx ρ k c value bits nbits)
include T

theorem w8 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 nbits :=
  (T.H.fields (8, 4, nbits) (by simp [fs])).1

theorem w12 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 12) 4 (bitsTag bits) :=
  (T.H.fields (12, 4, bitsTag bits) (by simp [fs])).1

theorem w16 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 16) 4 (bitsOff bits) :=
  (T.H.fields (16, 4, bitsOff bits) (by simp [fs])).1

theorem nb32 : nbits < 2 ^ 32 := by have := T.hnb; omega

theorem tag32 : bitsTag bits < 2 ^ 32 :=
  lt_of_lt_of_eq (FrameAddress.wordAt_lt T.w12) (by decide)

theorem off32 : bitsOff bits < 2 ^ 32 :=
  lt_of_lt_of_eq (FrameAddress.wordAt_lt T.w16) (by decide)

theorem L : LPre XX fr [] := lpre T.H T.ht

end TCtx

omit [Host] in
theorem so_rows : (so XX).seg.rows = c.s.seg.rows :=
  (Arith.Back.keeps_observe c.s (c.fp + value)).rows

omit [Host] in
/-- The observe's machine is the model's. -/
theorem so_eq : (c.s.observe (c.fp + value)).2 = so XX := rfl

omit [Host] in
/-- The observe's word is the slot's cell's. -/
theorem word_eq : (c.s.observe (c.fp + value)).1.word = (sl XX).1.word := by
  rw [show (c.s.observe (c.fp + value)).1 = (sl XX).1 from observe_fst (X := XX)]

omit [Host] in
theorem hdirty : ∀ x ∈ dirtyRs, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272) := by
  decide

/-! ## The bits' fault: the error exit 9580 -/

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

/-! ## The loop's head -/

/-- **At the loop's head on entry** (the cut `headO`) with the machine stepped to `s1`, the
logarithm `n` (ghosts `28`, `29`), `nbits` (ghost 35) and the bits' base (ghost 49):
`Body.HeadAt` at `j = 0`. -/
theorem head_at (H : HFrame c) {s1 : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {n bb : Nat}
    (hB : At2 k c.m0 8 (Out c) NoH headO (PF XX fr s1 Q) g st) (hN : NF n g) (hn : n < 2 ^ 128)
    (h35 : g 35 = BitVec.ofNat 64 nbits) (hnb : nbits < 2 ^ 32)
    (h49 : g 49 = BitVec.ofNat 64 bb) (hbb : bb < 2 ^ 32) :
    Body.HeadAt k c s1 bb nbits n 0 st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hB.p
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
  have hn1 : n / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hn)
  exact
    { pc := hB.pc
      rsp := hE.rsp
      df := hdf
      rbp := hB.m.regs .rbp (.lit 0) (by decide)
      r15 := hE.saved .r15 (by simp [kept])
      segW := hseg
      nbW := word 40 35 nbits (by decide) (by rw [h35]; exact toNat_ofNat_lt (by omega))
        (by decide) (by decide)
      bbW := word 1144 49 bb (by decide) (by rw [h49]; exact toNat_ofNat_lt (by omega))
        (by decide) (by decide)
      n0 := word 56 28 _ (by decide) hN.1 (by decide) (by decide)
      n1 := word 32 29 _ (by decide) hN.2 (by decide) (by decide)
      keep := hE.keep
      step := ⟨σ2, h2, tb2, hs.mono fun _ h ↦ ObsKit.wp_W H (PutKit.frIn_of (X := XX) H fr_ok) h⟩ }

/-- **From the loop's head on entry**, `nbits > 0` bits from `bb`, the machine `s1`: the loop,
then the next hint with the model's result. -/
theorem head_run (T : TCtx ρ k c value bits nbits) {s1 : SegMem GPow} {Q : SegHdrs → Prop}
    (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 1 1) {bb n : Nat} (hbb : bb + nbits ≤ maxCells) (hn0 : 0 < nbits)
    (hn : n < 2 ^ 128) (hres : RES = .ok (putEachSeg s1 bb (Body.bitF n) nbits))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH headO (PF XX fr s1 Q) g st) (hN : NF n g)
    (h35 : g 35 = BitVec.ofNat 64 nbits) (h49 : g 49 = BitVec.ofNat 64 bb) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st :=
  (Body.loop_run T.hp T.hO T.hG T.hSp T.H.toPieceCore hsr hr1 T.hnb hbb hn hn0
    (head_at T.H.toHFrame hA hN hn h35 T.nb32 h49 (by unfold maxCells at hbb; omega))).monoR
    fun _ h ↦ h.elim (fun h ↦ .inl ⟨h.1, _, hres, h.2⟩) fun h ↦ .inr (.inr h)

/-- **At the next hint** with the machine stepped to `s'`, the model's result `s'`. -/
theorem next_end (T : TCtx ρ k c value bits nbits) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k c.m0 8 (Out c) NoH exitNext (PF XX fr s' Q) g st) (hres : RES = .ok s')
    (hpc : st.pc = Host.addrOf (k + 250)) : Done ρ k c (fw c) RES st :=
  .inl ⟨hpc, s', hres, next_done T.H.toHFrame T.L.frIn rfl (by decide) (by decide) dirty_ok hB⟩

/-! ## The hint again after `heap_base` -/

/-- **From the hint read again after `heap_base`** (`reHB`), the heap's base `b` (ghost 49), the
machine `s''` after `heap_base`: the next hint, or the loop. -/
theorem reHB_run (T : TCtx ρ k c value bits nbits) {s'' : SegMem GPow}
    (hsr : SegMem.SameRanges c.s s'') (hr1 : Room ρ s'' 1 1) {b n : Nat} (hbb : b + nbits ≤ maxCells) (hn : n < 2 ^ 128)
    (hres : RES = .ok (putEachSeg s'' b (Body.bitF n) nbits)) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH reHB (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ NF n g ∧
      g 49 = BitVec.ofNat 64 b) g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hP, hN, h49⟩ := hA.p
  have hown := hsr.1
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have h8 := hint_val T.H.toHandlerPre (B := reHB) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wReHB ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `nbits = 0`: the next hint.
    have hz : zeroC.eval (reHB.envAt k g st.data) = true := hcd.1
    rw [zeroC_eval h8 T.nb32] at hz
    have h0 : nbits = 0 := of_decide_eq_true hz
    have hB := frame_edge (B := exitNext) (σ := []) (P' := PF XX fr s'' fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := []) rfl (by decide)) ok_RX.1
      ok_RX.2 (by decide) hm hpc id
    refine .done _ (next_end T hB ?_ hpc)
    rw [hres, h0]
    rfl
  · -- The loop.
    have hz : zeroC.eval (reHB.envAt k g st.data) = false := hcd.1
    rw [zeroC_eval h8 T.nb32] at hz
    have hn0 : 0 < nbits := Nat.pos_of_ne_zero (of_decide_eq_false hz)
    have hB := frame_edge (B := headO) (σ := σHH) (P' := PF XX fr s'' fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := [35, 49]) rfl (by decide))
      ok_RH.1 ok_RH.2 (by decide) hm hpc id
    refine head_run T hsr hr1 hbb hn0 hn hres hB
      ⟨by rw [gOf_nk (i := 28) rfl]; exact hN.1, by rw [gOf_nk (i := 29) rfl]; exact hN.2⟩
      h8 ?_
    show (Sym.un .trunc .W32 (.var 49)).eval (reHB.envAt k g st.data) = _
    exact ObsKit.trunc_ofNat h49 (by unfold maxCells at hbb; omega)

/-! ## `heap_base`'s return -/

/-- **Back from `heap_base`** of the pointer's cell `fp + p`, below `MAX_CELLS`: the error exit
9580 on its fault or the run past `MAX_CELLS`, else the hint read again (`ObsKit.afterHB_run`). -/
theorem afterHB_run {p : Nat} (T : TCtx ρ k c value (.heap p) nbits) (hp : c.fp + p < maxCells)
    {n : Nat} (hn : n < 2 ^ 128) {x : K}
    (hk : inK (c.s.observe (c.fp + value)).1.word = .ok x)
    (hdl : LeanVM.Prover.Exec.boundedDlog x nbits = some n) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterHB (fun g m ↦
      PHB (X c value (.heap p) nbits) fr (so (X c value (.heap p) nbits)) (c.fp + p) g m ∧
        NF n g ∧ g 35 = BitVec.ofNat 64 nbits) g st) :
    Eventually ρ.tr
      (Done ρ k c (fw c) (bitDecomposeExpM c.fp value (.heap p) nbits c.s)) st :=
  ObsKit.afterHB_run T.hp.ok T.hp.full T.hp.hin T.hE T.H.toHandlerPre T.L errPath (walkErrB T.hp) (walkAfterErrB T.hp)
    (by decide) (by decide) rfl rfl ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl ok_BErr.1 ok_BErr.2
    (by decide) ok_BRun.1 ok_BRun.2 ok_BR.1 ok_BR.2
    (fun hA hin k0 k1 k2 ↦ T.hp.walk hA hin wAfterHB ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k0 st' hm hcd.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k1 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 st' hm hcd.1 hcd.2.1 hpc, trivial⟩)
    (fun _ h ↦ h) hp T.nb32 so_seg_own so_rows (fun _ hb ↦ bde_err T.ht hk hdl hb)
    (fun _ _ he hN ↦ ⟨by rw [he 28 (by decide)]; exact hN.1, by rw [he 29 (by decide)]; exact hN.2⟩)
    (fun _ _ _ _ hbb _ _ hle hB ↦ reHB_run T (soAt_ranges.trans (bitsBaseS_ranges hbb)) (T.hroom.look.bitsBase hbb) hle hn (bde_ok T.ht hk hdl hbb) hB) hA

/-! ## The hint again after `bounded_dlog` -/

/-- **From the hint read again after `bounded_dlog`** (`hintH`), the logarithm `n`: the stack's
run or `heap_base`, then the loop, the next hint or the error exit 9580 (`ObsKit.bits_run`). -/
theorem hintH_run (T : TCtx ρ k c value bits nbits) {n : Nat} (hn : n < 2 ^ 128) {x : K}
    (hk : inK (c.s.observe (c.fp + value)).1.word = .ok x)
    (hdl : LeanVM.Prover.Exec.boundedDlog x nbits = some n) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hintH (fun g m ↦ PF XX fr (so XX) (fun _ ↦ True) g m ∧ NF n g)
      g st) :
    Eventually ρ.tr (Done ρ k c (fw c) RES) st := by
  obtain ⟨hP, hN⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have hfp : c.fp < 2 ^ 32 := T.H.locals.fpLt
  have h8 := hint_val T.H.toHandlerPre (B := hintH) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  have h12 := hint_val T.H.toHandlerPre (B := hintH) rfl hdirty hA hg.base hg.sa ho.q T.w12
    (by decide)
  have h16 := hint_val T.H.toHandlerPre (B := hintH) rfl hdirty hA hg.base hg.sa ho.q T.w16
    (by decide)
  have h55 : (hintH.envAt k g st.data).vars 55 = BitVec.ofNat 64 c.fp := ho.fp
  have hoff := T.off32
  have hnb := T.nb32
  refine ObsKit.bits_run T.hp.ok T.hp.full T.hp.hin T.hE T.H.toHandlerPre T.L errPath (walkErrB T.hp) (walkAfterErrB T.hp)
    (by decide) (by decide) ⟨rfl, rfl, rfl⟩ rfl (restA := [(50, 24)]) rfl rfl ok_HE.1
    (by rw [List.append_nil]; exact ok_HE.2.2) (fun _ h ↦ by cases h) ok_HE.2.1
    (by rw [List.append_nil]; exact ok_HE.2.2) (fun _ h ↦ by cases h) (Z := exitNext) (Hd := headO)
    (C := afterHB)
    (tC := tagC) (rC := runC) (zC := zeroC) (cC := cellC)
    (fun hA hin k0 k1 k2 k3 k4 ↦ T.hp.walk hA hin wHintH ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k0 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k1 st' hm hcd.1 hcd.2.1 hcd.2.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 st' hm hcd.1 hcd.2.1 hcd.2.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k3 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k4 st' hm hcd.1 hcd.2.1 hpc, trivial⟩)
    (fun _ h ↦ h) so_seg_own so_rows (fun _ hb ↦ bde_err T.ht hk hdl hb) hA (On.hintC hg ho.q T.hp rfl (by decide) _) (fun h ↦ h.1)
    (tagC_eval h12 T.tag32) (runC_eval h55 h16 h8 (by omega)) (zeroC_eval h8 hnb)
    (cellC_eval h55 h16 (by omega)) ?_ ?_ ?_
  · -- `nbits = 0` on the stack: the next hint.
    rintro b rfl h0 hbb st' hm hpc
    have hB := frame_edge (B := exitNext) (σ := [])
      (P' := PF (X c value (.stack b) nbits) fr (so (X c value (.stack b) nbits)) fun _ ↦ True) T.L
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
      (lookup_none (ks := []) rfl (by decide)) ok_HX.1 ok_HX.2 (by decide) hm hpc id
    refine .done _ (next_end T hB ?_ hpc)
    rw [bde_ok T.ht hk hdl (bits_stack_ok hbb), h0]
    rfl
  · -- The stack's run: the loop.
    rintro b rfl hn0 hbb st' hm hpc
    have hB := frame_edge (B := headO) (σ := σHS)
      (P' := PF (X c value (.stack b) nbits) fr (so (X c value (.stack b) nbits)) fun _ ↦ True) T.L
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
      (lookup_none (ks := [35, 49]) rfl (by decide)) ok_HH.1 ok_HH.2 (by decide) hm hpc id
    refine head_run T (soAt_ranges (X := X c value (.stack b) nbits)) (T.hroom.look.mono (by decide) (by decide)) (bb := c.fp + b) hbb hn0 hn
      (bde_ok T.ht hk hdl (bits_stack_ok hbb)) hB
      ⟨by rw [gOf_nk (i := 28) rfl]; exact hN.1, by rw [gOf_nk (i := 29) rfl]; exact hN.2⟩
      h8 ?_
    show (Sym.un .trunc .W32 ObsKit.offH).eval (hintH.envAt k g st.data) = _
    exact ObsKit.trunc_ofNat (offH_eval h55 h16) (by unfold maxCells at hbb; omega)
  · -- `heap_base`.
    rintro q rfl hq st1 hm hpc
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_HB
    refine (heapBase_leaf T.hp.ok T.hp.full T.hp.hin (B := afterHB) (cell := c.fp + q) T.hHB T.L (restA := [(50, 24)]) rfl
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hP so_seg_own soAt_ranges (T.hcs.core soAt_core) (T.hroom.look.mono (by decide) (by decide)) (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q)
      ⟨104, by decide, by decide⟩ (lookup_none (ks := [35]) rfl (by decide)) hok hlim hcov hrsp
      hrdi hrsi hrdx ?_ hm hpc (R := fun g' ↦ NF n g' ∧ g' 35 = BitVec.ofNat 64 nbits)
      fun d2 ↦ ⟨⟨by rw [ObsKit.gC_hb (by decide) (by decide) rfl]; exact hN.1,
        by rw [ObsKit.gC_hb (by decide) (by decide) rfl]; exact hN.2⟩, h8⟩).bindR
      fun st2 h2 ↦ ?_
    · have hq' : c.fp + q < 268435456 := hq
      rw [offH_eval h55 h16, BitVec.toNat_setWidth, toNat_ofNat_lt (by simp only [bitsOff]; omega)]
      exact Nat.mod_eq_of_lt (by simp only [bitsOff]; omega)
    · rcases h2 with h2 | h2
      · exact afterHB_run T hq hn hk hdl h2
      · exact .done _ (.inr (.inr h2))

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs
