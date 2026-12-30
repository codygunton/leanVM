module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Mu
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Front
public import ProverX64V3Clmul.Execute.SegWalk.Streams
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), to the read loop: the steps

The handler's path to its read loop is a `PutKit` piece (`ObsKit.X` with no cell), the hint's
fields its ghosts `60` to `64` (`fs`). From the entry (`ObsKit.entry_at`): the bits' base on the
stack, or through `heap_base` (`ObsKit.heapBase_leaf`, then the hint read again at `reHB`); the
bits' fault through the shared `ExecError::new` to the error exit 9580; else the read loop's head
at `j = 0` (`Body.HeadAt`) or, with `nbits = 0`, the word's end (`AtEnd`). The tests and the
fault's path are `ObsKit.Front`'s (`bits_run`, `afterHB_run`), this handler's cuts and walks their
instances (`errPath`, `walkErrB`, `walkAfterErrB`).

- `FCtx`: the handler's facts on this path;
- `AtEnd`: at the word's end, the word `w`, the machine stepped to `s'`;
- `entry_run`: from the entry, `FrontOut`: the handler's end (`ObsKit.Done`) with the model's fault,
  or the head or the word's end with the model's bits' base.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt sub8_add ult_ofNat)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre AtP KeptG regions_rs cut_word
  hintF_leaf lookup_none)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (errExits kept BitsAt)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done hint_val frame_edge PHB heapBase_leaf
  bitsTag bitsOff bits_stack_ok)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS heapBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- **The hint's fields**: `dst` (`4`, ghost 60), `nbits` (`8`, 61), `floor` (`12`, 62), the
bits' tag (`16`, 63) and offset (`20`, 64), each a `u32`. -/
def fs (bits : Exec.BitsDest) (dst nbits floor : Nat) : List (Nat × Nat × Nat) :=
  [(4, 4, dst), (8, 4, nbits), (12, 4, floor), (16, 4, bitsTag bits), (20, 4, bitsOff bits)]

/-- **The piece**: the handler's context, no cell, the hint's fields. -/
def X (c : HCtx) (bits : Exec.BitsDest) (dst nbits floor : Nat) : PCtx :=
  ObsKit.X c 0 (fs bits dst nbits floor)

/-- The piece's frame ranges: the handler's writes. -/
abbrev fr : List (Nat × Nat) := fwRs

/-- **The handler's facts on its path to the loop**: its code placed, `ExecError::new`'s and
`heap_base`'s contracts, `ObsKit`'s precondition with the hint's fields. -/
structure FCtx [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (bits : Exec.BitsDest) (dst nbits floor : Nat) :
    Prop where
  hp : On ρ k c
  hE : ExecErrorNewE ρ c.rt c.S
  hHB : HeapBaseE ρ c.rt c.S
  hcs : CacheSound c.s
  H : ObsKit.OPre c 24 (fs bits dst nbits floor)

/-- **At the word's end** (`.LBB520_187`, 1106): RSP `R`, the direction flag clear, the word `w`'s
halves in R13 and R14, R15 the entry's, the frame outside the handler's writes the entry's, the
machine stepped from the handler's entry to `s'`. -/
structure AtEnd [Host] (k : Nat) (c : HCtx) (w : Nat) (s' : SegMem GPow) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 1106)
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  r13 : reg st.data .r13 = BitVec.ofNat 64 (w % 2 ^ 64)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (w / 2 ^ 64)
  r15 : reg st.data .r15 = reg c.m0 .r15
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
    st.data.dmem.get? p = c.m0.dmem.get? p
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
    σ' h' s' tb' c.m0 st.data

/-- **Past the bits' base**: the handler's end with the model's result, or the bits' base `b` and
the machine `s1` (the entry's own ranges and rows), the run below `MAX_CELLS`, and the read loop's
head at `j = 0` or, with `nbits = 0`, the word's end. -/
def FrontOut [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (bits : Exec.BitsDest) (dst nbits floor : Nat)
    (st : MachineState) : Prop :=
  Done ρ k c (fw c) (log2CeilM c.fp bits dst nbits floor c.s) st ∨
    ∃ b s1, bitsBaseS (M := SegMem GPow) c.fp bits nbits c.s = .ok (b, s1) ∧
      s1.seg.own = c.s.seg.own ∧ s1.seg.rows = c.s.seg.rows ∧ b + nbits ≤ maxCells ∧
      ((0 < nbits ∧ Body.HeadAt k c s1 b nbits 0 st) ∨ (nbits = 0 ∧ AtEnd k c 0 s1 st))

end

/-! ## The tests -/

public section

variable [Kraken.Labels] {env : Env}

/-- **A hint's `u32` field** (ghost `j`). -/
theorem u32_eval {j v : Nat} (h : env.vars j = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) :
    (u32 j).eval env = BitVec.ofNat 64 v := by
  show UnOp.apply (.bytes 0 4) .W64 (env.vars j) = _
  rw [h, Pow.bytes4_ofNat hv]

theorem offS_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h64 : env.vars 64 = BitVec.ofNat 64 b) (hb : b < 2 ^ 32) :
    offS.eval env = BitVec.ofNat 64 (a + b) := by
  show BinOp.apply .add .W64 (env.vars 55) ((u32 64).eval env) = _
  rw [h55, u32_eval h64 hb, ObsKit.add64]

theorem tagC_eval {t : Nat} (h63 : env.vars 63 = BitVec.ofNat 64 t) (ht : t < 2 ^ 32) :
    tagC.eval env = !decide (t = 1) := by
  show (!CmpOp.apply .eq .W32 ((u32 63).eval env) (BitVec.ofNat 64 1)) = _
  rw [u32_eval h63 ht, ObsKit.eq32 (ObsKit.low32_ofNat _) (ObsKit.low32_ofNat _) ht (by decide)]

theorem runC_eval {a b n : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h64 : env.vars 64 = BitVec.ofNat 64 b) (h61 : env.vars 61 = BitVec.ofNat 64 n)
    (hb : b < 2 ^ 32) (hn : n < 2 ^ 32) (hlt : a + b + n < 2 ^ 64) :
    runC.eval env = decide (maxCells < a + b + n) := by
  show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (offS.eval env) ((u32 61).eval env))
      (BitVec.ofNat 64 268435456) &&
    !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (offS.eval env) ((u32 61).eval env))
      (BitVec.ofNat 64 268435456)) = _
  rw [offS_eval h55 h64 hb, u32_eval h61 hn, ObsKit.add64]
  exact ObsKit.past_eval hlt

theorem zeroC_eval {n : Nat} (h61 : env.vars 61 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    zeroC.eval env = decide (n = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((u32 61).eval env) ((u32 61).eval env))
    (BitVec.ofNat 64 0) = _
  rw [u32_eval h61 hn]
  refine ObsKit.eq32 ?_ (ObsKit.low32_ofNat 0) hn (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

theorem cellC_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h64 : env.vars 64 = BitVec.ofNat 64 b) (hb : b < 2 ^ 32) (hlt : a + b < 2 ^ 64) :
    cellC.eval env = !decide (a + b < maxCells) := by
  show (!CmpOp.apply .ult .W64 (offS.eval env) (BitVec.ofNat 64 268435456)) = _
  rw [offS_eval h55 h64 hb, ult_ofNat hlt (by decide)]
  rfl

end

/-! ## The piece -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {bits : Exec.BitsDest} {dst nbits floor : Nat}

local notation "XX" => X c bits dst nbits floor

omit [Host] in
theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide

omit [Host] in
theorem dirty_ok : ObsKit.DirtyIn dirtyRs fwRs = true := by decide

omit [Host] in
theorem hdirty : ∀ x ∈ dirtyRs, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272) := by
  decide

omit [Host] in
/-- **The entry is an entry cut** of `ObsKit`'s shape. -/
theorem entry_shape : ObsKit.EntryShape entry 24 (fs bits dst nbits floor) [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`ObsKit`'s precondition** from the handler's, the loop's locals and the hint's fields. -/
theorem opre (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q bits dst nbits floor) :
    ObsKit.OPre c 24 (fs bits dst nbits floor) where
  toHandlerPre := H
  locals2 := hl2
  fields f hf := by
    obtain ⟨hb, hd, hn, hfl⟩ := hh
    have ht : WordAt c.m0.dmem (c.q + 16#64) 4 (bitsTag bits) := by cases bits <;> exact hb.1
    have ho : WordAt c.m0.dmem (c.q + 20#64) 4 (bitsOff bits) := by
      have e : c.q + 20#64 = c.q + 16#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
      rw [e]
      cases bits <;> exact hb.2
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hd, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hn, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨hfl, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ht, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨ho, by dsimp only; omega, by dsimp only; omega⟩
  nLe := by decide

namespace FCtx

variable (T : FCtx ρ k c bits dst nbits floor)
include T

theorem L : LPre XX fr [] where
  toHFrame := T.H.toHFrame
  ex := ObsKit.X_exOk
  tlt := by show 0 < 2 ^ 28; decide
  frIn := PutKit.frIn_of T.H.toHFrame fr_ok
  osOk := by simp

theorem w8 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 nbits :=
  (T.H.fields (8, 4, nbits) (by simp [fs])).1

theorem nb32 : nbits < 2 ^ 32 := lt_of_lt_of_eq (FrameAddress.wordAt_lt T.w8) (by decide)

theorem tag32 : bitsTag bits < 2 ^ 32 := by cases bits <;> simp [bitsTag]

theorem off32 : bitsOff bits < 2 ^ 32 :=
  lt_of_lt_of_eq (FrameAddress.wordAt_lt (T.H.fields (20, 4, bitsOff bits) (by simp [fs])).1)
    rfl

end FCtx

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

/-! ## The loop's head and the word's end -/

/-- **At the loop's head on entry** (the cut `head`) with the machine stepped to `s1`, `nbits`
(ghost 35) and the bits' base (ghost 49): `Body.HeadAt` at `j = 0`. -/
theorem head_at (H : HFrame c) {s1 : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {bb : Nat}
    (hB : At2 k c.m0 8 (Out c) NoH head (PF XX fr s1 Q) g st)
    (h35 : g 35 = BitVec.ofNat 64 nbits) (hnb : nbits < 2 ^ 32)
    (h49 : g 49 = BitVec.ofNat 64 bb) (hbb : bb < 2 ^ 32) :
    Body.HeadAt k c s1 bb nbits 0 st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hB.p
  have hreg := regions_rs (k := k) (B := head) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (head.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1 : (head.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hb0 : (head.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have hb1 : (head.envAt k g st.data).base 1 = c.sa := Env.base_eq h1
  have hE := exit_endG (kept := kept) H hB h0 (by decide)
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; decide) hdf
    (fun _ hd hp ↦ ObsKit.dirty_fw H dirty_ok h0 h1 hd hp)
  have word : ∀ (o j x : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ head.words → (g j).toNat = x →
      8 ≤ o → o ≤ 2800 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 (o - 8)) 8 x :=
    fun o j x hw hx ho1 ho2 ↦ by
      have := cut_word hB hw (x := x) hx (by rw [← hx]; exact lt_of_lt_of_eq (g j).isLt (by decide))
      rwa [hb0, sub8_add _ o (by omega)] at this
  have hseg := cut_word hB (r := 0) (off := 8) (n := 8) (v := .ptr 1 0) (by decide)
    (x := c.sa.toNat)
    (by
      show ((head.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (lt_of_lt_of_eq c.sa.isLt (by decide))
  rw [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at hseg
  exact
    { pc := hB.pc
      rsp := hE.rsp
      df := hdf
      r13 := by
        rw [show reg st.data .r13 = BitVec.ofNat 64 0 from hB.m.regs .r13 (.lit 0) (by decide),
          log2Word_zero]
        rfl
      r14 := by
        rw [show reg st.data .r14 = BitVec.ofNat 64 0 from hB.m.regs .r14 (.lit 0) (by decide),
          log2Word_zero, Nat.zero_div]
      r15 := hE.saved .r15 (by simp [kept])
      segW := hseg
      nbW := word 32 35 nbits (by decide) (by rw [h35]; exact toNat_ofNat_lt (by omega))
        (by decide) (by decide)
      bW := word 56 49 bb (by decide) (by rw [h49]; exact toNat_ofNat_lt (by omega))
        (by decide) (by decide)
      keep := hE.keep
      step := ⟨σ2, h2, tb2, hs.mono fun _ h ↦ ObsKit.wp_W H (PutKit.frIn_of (X := XX) H fr_ok) h⟩
      rbx := (hB.m.regs .rbx (.lit 0) (by decide)).trans rfl }

/-- **At the word's end** (the cut `ends`) with the machine stepped to `s1`: `AtEnd` with the word
`0`. -/
theorem ends_at (H : HFrame c) {s1 : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hB : At2 k c.m0 8 (Out c) NoH ends (PF XX fr s1 Q) g st) :
    AtEnd k c 0 s1 st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hB.p
  have hreg := regions_rs (k := k) (B := ends) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (ends.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1 : (ends.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hE := exit_endG (kept := kept) H hB h0 (by decide)
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; decide) hdf
    (fun _ hd hp ↦ ObsKit.dirty_fw H dirty_ok h0 h1 hd hp)
  exact
    { pc := hB.pc
      rsp := hE.rsp
      df := hdf
      r13 := hB.m.regs .r13 (.lit 0) (by decide)
      r14 := by
        rw [show reg st.data .r14 = BitVec.ofNat 64 0 from hB.m.regs .r14 (.lit 0) (by decide),
          Nat.zero_div]
      r15 := hE.saved .r15 (by simp [kept])
      keep := hE.keep
      step := ⟨σ2, h2, tb2, hs.mono fun _ h ↦ ObsKit.wp_W H (PutKit.frIn_of (X := XX) H fr_ok) h⟩ }

/-! ## The hint again after `heap_base` -/

/-- **From the hint read again after `heap_base`** (`reHB`), the heap's base `b` (ghost 49), the
machine `s''` after `heap_base`: the head or the word's end. -/
theorem reHB_run (T : FCtx ρ k c bits dst nbits floor) {s'' : SegMem GPow}
    (hown : s''.seg.own = c.s.seg.own) {b : Nat} (hbb : b + nbits ≤ maxCells)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH reHB (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧
      g 49 = BitVec.ofNat 64 b) g st) :
    Eventually ρ.tr (fun st' ↦ (0 < nbits ∧ Body.HeadAt k c s'' b nbits 0 st') ∨
      (nbits = 0 ∧ AtEnd k c 0 s'' st')) st := by
  obtain ⟨hP, h49⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have h8 := hint_val T.H.toHandlerPre (B := reHB) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  have hz := ObsKit.zeroC_eval h8 T.nb32
  refine T.hp.walk hA (On.hintC hg ho.q T.hp rfl (by decide) _) wReHB ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `nbits > 0`: the loop's head.
    have h : (!ObsKit.zeroC.eval (reHB.envAt k g st.data)) = true := hcd.1
    rw [hz] at h
    have hn0 : 0 < nbits := by simp at h; omega
    have hB := frame_edge (B := head) (σ := σR) (P' := PF XX fr s'' fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := [35, 49]) rfl (by decide))
      ok_RH.1 ok_RH.2 (by decide) hm hpc id
    refine .done _ (.inl ⟨hn0, head_at T.H.toHFrame hB h8 T.nb32 ?_ (by unfold maxCells at hbb; omega)⟩)
    show (Sym.un .trunc .W32 (.var 49)).eval (reHB.envAt k g st.data) = _
    exact ObsKit.trunc_ofNat h49 (by unfold maxCells at hbb; omega)
  · -- `nbits = 0`: the word's end.
    have h : (!ObsKit.zeroC.eval (reHB.envAt k g st.data)) = false := hcd.1
    rw [hz] at h
    have h0 : nbits = 0 := by simpa using h
    have hB := frame_edge (B := ends) (σ := []) (P' := PF XX fr s'' fun _ ↦ True) T.L rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) hown (lookup_none (ks := []) rfl (by decide))
      ok_REnds.1 ok_REnds.2 (by decide) hm hpc id
    exact .done _ (.inr ⟨h0, ends_at T.H.toHFrame hB⟩)

/-! ## `heap_base`'s return -/

/-- **Back from `heap_base`** of the pointer's cell `fp + p`, below `MAX_CELLS`: the error exit
9580 on its fault or the run past `MAX_CELLS`, else the hint read again (`ObsKit.afterHB_run`). -/
theorem afterHB_run {p : Nat} (T : FCtx ρ k c (.heap p) dst nbits floor) (hp : c.fp + p < maxCells)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterHB (fun g m ↦
      PHB (X c (.heap p) dst nbits floor) fr c.s (c.fp + p) g m ∧
        g 35 = BitVec.ofNat 64 nbits) g st) :
    Eventually ρ.tr (FrontOut ρ k c (.heap p) dst nbits floor) st :=
  ObsKit.afterHB_run T.hp.ok T.hp.full T.hp.hin T.hE T.H.toHandlerPre T.L errPath (walkErrB T.hp) (walkAfterErrB T.hp)
    (by decide) (by decide) rfl rfl ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl ok_BErr.1 ok_BErr.2
    (by decide) ok_BRun.1 ok_BRun.2 ok_BR.1 ok_BR.2
    (fun hA hin k0 k1 k2 ↦ T.hp.walk hA hin wAfterHB ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k0 st' hm hcd.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k1 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 st' hm hcd.1 hcd.2.1 hpc, trivial⟩)
    (fun _ h ↦ .inl h) hp T.nb32 rfl rfl (fun _ hb ↦ l2_err hb) (RR := fun _ ↦ True)
    (fun _ _ _ _ ↦ trivial)
    (fun b s'' _ _ hbb hown hrows hle hB ↦ (reHB_run T hown hle
      (PutKit.at2_withP hB ⟨hB.p.1, hB.p.2.2⟩)).monoR fun _ h ↦
        .inr ⟨b, s'', hbb, hown, hrows, hle, h⟩)
    (PutKit.at2_withP hA ⟨hA.p.1, trivial, hA.p.2⟩)

/-! ## The entry -/

/-- **From the handler's entry**: the bits' base on the stack or through `heap_base`, to the read
loop's head or the word's end, or the handler's end with the model's fault (`FrontOut`,
`ObsKit.bits_run`). -/
theorem entry_run (T : FCtx ρ k c bits dst nbits floor) :
    Eventually ρ.tr (FrontOut ρ k c bits dst nbits floor)
      ⟨c.m0, Host.addrOf (k + 1076)⟩ := by
  set gE' := PutKit.gE XX
  have hA : At2 k c.m0 8 (Out c) NoH entry (ObsKit.PE c 0 (fs bits dst nbits floor) fr) gE'
      ⟨c.m0, Host.addrOf (k + 1076)⟩ :=
    ObsKit.entry_at (k := k) T.H (by simp) entry_shape
  have hP := hA.p
  have ho := ObsKit.ogh hP.1
  have hfp : c.fp < 2 ^ 32 := T.H.locals.fpLt
  have h55 : (entry.envAt k gE' c.m0).vars 55 = BitVec.ofNat 64 c.fp := ho.fp
  have h61 : (entry.envAt k gE' c.m0).vars 61 = BitVec.ofNat 64 nbits :=
    ho.field 1 (by simp [fs])
  have h63 : (entry.envAt k gE' c.m0).vars 63 = BitVec.ofNat 64 (bitsTag bits) :=
    ho.field 3 (by simp [fs])
  have h64 : (entry.envAt k gE' c.m0).vars 64 = BitVec.ofNat 64 (bitsOff bits) :=
    ho.field 4 (by simp [fs])
  have hnb := T.nb32
  have hoff := T.off32
  refine ObsKit.bits_run T.hp.ok T.hp.full T.hp.hin T.hE T.H.toHandlerPre T.L errPath (walkErrB T.hp) (walkAfterErrB T.hp)
    (by decide) (by decide) ⟨rfl, rfl, rfl⟩ rfl (restA := [(50, 24)]) rfl rfl ok_entryErr.1
    (by rw [List.append_nil]; exact ok_entryErr.2.2) (fun _ h ↦ by cases h) ok_entryErr.2.1
    (by rw [List.append_nil]; exact ok_entryErr.2.2) (fun _ h ↦ by cases h) (Z := ends) (Hd := head)
    (C := afterHB) (tC := tagC) (rC := runC) (zC := zeroC) (cC := cellC)
    (fun hA hin k0 k1 k2 k3 k4 ↦ T.hp.walk hA hin wEntry ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ k0 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k1 st' hm hcd.1 hcd.2.1 hcd.2.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k2 st' hm hcd.1 hcd.2.1 hcd.2.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k3 st' hm hcd.1 hcd.2.1 hpc,
        fun st' ⟨hm, hcd, hpc⟩ ↦ k4 st' hm hcd.1 hcd.2.1 hpc, trivial⟩)
    (fun _ h ↦ .inl h) rfl rfl (fun _ hb ↦ l2_err hb) hA (On.hintC hP.1 ho.q T.hp rfl (by decide) _) id (tagC_eval h63 T.tag32)
    (runC_eval h55 h64 h61 hoff hnb (by omega)) (zeroC_eval h61 hnb)
    (cellC_eval h55 h64 hoff (by omega)) ?_ ?_ ?_
  · -- `nbits = 0` on the stack: the word's end.
    rintro b rfl h0 hbb st' hm hpc
    have hB := frame_edge (B := ends) (σ := [])
      (P' := PF (X c (.stack b) dst nbits floor) fr c.s fun _ ↦ True) T.L rfl rfl ⟨rfl, rfl, rfl⟩
      rfl hA (fun h ↦ h) rfl (lookup_none (ks := []) rfl (by decide)) ok_entryEnds.1
      ok_entryEnds.2 (by decide) hm hpc id
    exact .done _ (.inr ⟨c.fp + b, c.s, bits_stack_ok hbb, rfl, rfl, hbb,
      .inr ⟨h0, ends_at T.H.toHFrame hB⟩⟩)
  · -- The stack's run: the loop's head.
    rintro b rfl hn0 hbb st' hm hpc
    have hB := frame_edge (B := head) (σ := σS)
      (P' := PF (X c (.stack b) dst nbits floor) fr c.s fun _ ↦ True) T.L rfl rfl ⟨rfl, rfl, rfl⟩
      rfl hA (fun h ↦ h) rfl (lookup_none (ks := [35, 49]) rfl (by decide)) ok_entryHead.1
      ok_entryHead.2 (by decide) hm hpc id
    refine .done _ (.inr ⟨c.fp + b, c.s, bits_stack_ok hbb, rfl, rfl, hbb,
      .inl ⟨hn0, head_at T.H.toHFrame hB (u32_eval h61 hnb) hnb ?_
        (by unfold maxCells at hbb; omega)⟩⟩)
    show (Sym.un .trunc .W32 offS).eval (entry.envAt k gE' c.m0) = _
    exact ObsKit.trunc_ofNat (offS_eval h55 h64 hoff) (by unfold maxCells at hbb; omega)
  · -- `heap_base`.
    rintro q rfl hq st1 hm hpc
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_entryHB
    refine (heapBase_leaf T.hp.ok T.hp.full T.hp.hin (B := afterHB) (cell := c.fp + q) T.hHB T.L (restA := [(50, 24)]) rfl
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hP rfl (.refl _) T.hcs T.hp.hin.room (ObsKit.hint_mapped T.H.toHandlerPre rfl ho.q)
      ⟨104, by decide, by decide⟩ (lookup_none (ks := [35]) rfl (by decide)) hok hlim hcov hrsp
      hrdi hrsi hrdx ?_ hm hpc (R := fun g' ↦ g' 35 = BitVec.ofNat 64 nbits)
      fun d2 ↦ ?_).bindR fun st2 h2 ↦ ?_
    · have hq' : c.fp + q < 268435456 := hq
      rw [offS_eval h55 h64 hoff, BitVec.toNat_setWidth,
        toNat_ofNat_lt (by simp only [bitsOff]; omega)]
      exact Nat.mod_eq_of_lt (by simp only [bitsOff]; omega)
    · show (gC σHB [] ObsKit.resHB (entry.envAt k gE' c.m0) d2) 35 = _
      simp only [gC, List.find?_nil, ObsKit.resHB, List.find?_cons, sv, σHB, List.lookup]
      exact u32_eval h61 hnb
    · rcases h2 with h2 | h2
      · exact afterHB_run T hq h2
      · exact .done _ (.inl (.inr (.inr h2)))

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front
