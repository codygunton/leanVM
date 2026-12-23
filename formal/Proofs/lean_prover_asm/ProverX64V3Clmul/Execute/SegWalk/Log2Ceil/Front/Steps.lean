module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Mu
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.BitsBase
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Tests
public import ProverX64V3Clmul.Execute.SegWalk.Streams
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), to the read loop: the steps

The handler's path to its read loop is a `PutKit` piece (`ObsKit.X` with no cell), the hint's
fields its ghosts `60` to `64` (`fs`). From the entry (`ObsKit.entry_at`): the bits' base on the
stack, or through `heap_base` (`ObsKit.heapBase_leaf`, then the hint read again at `reHB`); the
bits' fault through the shared `ExecError::new` to the error exit 9580 (`errB_done`); else the
read loop's head at `j = 0` (`Body.HeadAt`) or, with `nbits = 0`, the word's end (`AtEnd`).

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
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done err_done hint_val gOf_nk frame_edge err_leafG
  err_exit PHB heapBase_leaf heapBase_own heapBase_rows nicheC runHC nicheC_eval runHC_eval
  bytes_eval trunc_toNat bits_stack_ok bits_stack_err bits_heap_cell_err bits_heap_err
  bits_heap_ok bits_heap_run_err)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS heapBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- The bits' destination's tag (`0` stack, `1` heap) and offset, as the hint stores them. -/
def bitsTag : Exec.BitsDest → Nat
  | .stack _ => 0
  | .heap _ => 1

def bitsOff : Exec.BitsDest → Nat
  | .stack b => b
  | .heap p => p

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
structure FCtx [Host] (k : Nat) (c : HCtx) (bits : Exec.BitsDest) (dst nbits floor : Nat) :
    Prop where
  hp : Placed code k
  hE : ExecErrorNewSpec c.rt c.S
  hHB : HeapBaseSpec c.rt c.S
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
def FrontOut [Host] (k : Nat) (c : HCtx) (bits : Exec.BitsDest) (dst nbits floor : Nat)
    (st : MachineState) : Prop :=
  Done k c (fw c) (log2CeilM c.fp bits dst nbits floor c.s) st ∨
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

/-- A ghost's low half, a `u32` below `2^32`. -/
theorem trunc_ofNat {s : Sym} {b : Nat} (h : s.eval env = BitVec.ofNat 64 b) (hb : b < 2 ^ 32) :
    (Sym.un .trunc .W32 s).eval env = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (s.eval env)).toNat = _
  rw [trunc_toNat, h, toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt hb

end

/-! ## The piece -/

public section

variable [Host] {k : Nat} {c : HCtx} {bits : Exec.BitsDest} {dst nbits floor : Nat}

local notation "XX" => X c bits dst nbits floor
local notation "RES" => log2CeilM c.fp bits dst nbits floor c.s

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

variable (T : FCtx k c bits dst nbits floor)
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

/-- **The hint's bytes are data memory** at a cut that re-opened it. -/
theorem hint_mapped (H : HandlerPre c) {B : Cut2} (hrs : B.rs = PutKit.rs ++ [(50, 24)])
    {g : Nat → BitVec 64} (hq : g 50 = c.q) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) → 2 ≤ r →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hb hr i hi
  rw [regions_rs (k := k) hrs] at hb
  rcases r with _ | _ | _ | r
  · omega
  · omega
  · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hq]
    exact H.hint.mapped i (by simp only [hintBytes]; omega)
  · simp at hb

/-- A cut over the frame and the segment alone: no region past the segment. -/
theorem rs_none {B : Cut2} (hrs : B.rs = PutKit.rs) {g : Nat → BitVec 64} {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) → 2 ≤ r →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hb hr
  rw [regions_rs (k := k) (B := B) (rest := []) (by rw [hrs, List.append_nil]),
    List.getElem?_eq_none (by simp; omega)] at hb
  cases hb

/-! ## The bits' fault: the error exit 9580 -/

/-- **From `errB`**, the fault's tag `tag` the low `u32` of ghost `49`, the machine stepped to
`s'`: the shared `ExecError::new`, then the error exit 9580, or a stop entry. -/
theorem errB_run (T : FCtx k c bits dst nbits floor) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hso : s'.seg.own = c.s.seg.own) {tag : Nat} (htag : tag < 2 ^ 32) (h5 : tag ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH errB
      (fun g m ↦ PF XX fr s' Q g m ∧ (g 49).toNat % 2 ^ 32 = tag) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 9580) ∧
      ErrOut c (fw c) kept s' (ErrStored c tag) st'.data) ∨ AtStop st') st := by
  obtain ⟨hP, h49⟩ := hA.p
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htg⟩ := ok_errB
  refine hA.walk T.hp wErrB ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (err_leafG (os := []) (tag := tag) T.hE T.H.toPieceCore T.L.frIn (A := errB)
    (B := afterErrB) (restA := []) rfl rfl rfl hA hP hso (rs_none rfl) (ObsKit.ogh hP.1).prog hm
    hpc hok hlim (by decide) hcov hrsp hrdi hrcx hrsi htg ?_ htag h5 rfl rfl rfl
    (by decide)).bind fun st2 h2 ↦ ?_
  · show (UnOp.apply .trunc .W32 (g 49)).toNat % 2 ^ 32 = tag
    rw [trunc_toNat, Nat.mod_mod]
    exact h49
  rcases h2 with h2 | h2
  · exact h2.walk T.hp wAfterErrB ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ .done _
      (.inl ⟨hpc3, (err_exit (fwRs := fwRs) (A := afterErrB) (E := exitErrB) T.H.toHFrame h2 hm3
        hpc3 ok_afterErrB.1 ok_afterErrB.2 rfl rfl rfl rfl rfl dirty_ok).2⟩), trivial⟩
  · exact .done _ (.inr h2)

/-- **A bits' fault as the handler's end**: the model's fault, the machine with `c.s`'s rows. -/
theorem errB_done (T : FCtx k c bits dst nbits floor) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hso : s'.seg.own = c.s.seg.own) (hrows : s'.seg.rows = c.s.seg.rows) {f : Fault}
    (hb : bitsBaseS (M := SegMem GPow) c.fp bits nbits c.s = .error f) {tag : Nat}
    (htag : tag < 2 ^ 32) (h5 : tag ≠ 5) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH errB
      (fun g m ↦ PF XX fr s' Q g m ∧ (g 49).toNat % 2 ^ 32 = tag) g st) :
    Eventually (step1 Host.exe) (FrontOut k c bits dst nbits floor) st :=
  (errB_run T hso htag h5 hA).mono fun _ h ↦ .inl (h.elim
    (fun h ↦ err_done (by decide) (by decide) h.1 (l2_err hb) hrows h.2) fun h ↦ .inr (.inr h))

/-- `OutOfMemory`'s tag, ghost `49` at `errB` from a leaf that sets it to `6`. -/
theorem oom49 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} :
    (gOf σOom (A.envAt k g d) 49).toNat % 2 ^ 32 = 6 := rfl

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
theorem reHB_run (T : FCtx k c bits dst nbits floor) {s'' : SegMem GPow}
    (hown : s''.seg.own = c.s.seg.own) {b : Nat} (hbb : b + nbits ≤ maxCells)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH reHB (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧
      g 49 = BitVec.ofNat 64 b) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (0 < nbits ∧ Body.HeadAt k c s'' b nbits 0 st') ∨
      (nbits = 0 ∧ AtEnd k c 0 s'' st')) st := by
  obtain ⟨hP, h49⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have h8 := hint_val T.H.toHandlerPre (B := reHB) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  have hz := ObsKit.zeroC_eval h8 T.nb32
  refine hA.walk T.hp wReHB ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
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
    exact trunc_ofNat h49 (by unfold maxCells at hbb; omega)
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
9580 on its fault or the run past `MAX_CELLS`, else the hint read again. -/
theorem afterHB_run {p : Nat} (T : FCtx k c (.heap p) dst nbits floor) (hp : c.fp + p < maxCells)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterHB (fun g m ↦
      PHB (X c (.heap p) dst nbits floor) fr c.s (c.fp + p) g m ∧
        g 35 = BitVec.ofNat 64 nbits) g st) :
    Eventually (step1 Host.exe) (FrontOut k c (.heap p) dst nbits floor) st := by
  obtain ⟨hPHB, h35⟩ := hA.p
  unfold PHB at hPHB
  cases hres : heapBaseS (M := SegMem GPow) (c.fp + p) c.s with
  | ok q =>
    obtain ⟨b, s''⟩ := q
    rw [hres] at hPHB
    obtain ⟨hPF, h27, h27b, -⟩ := hPHB
    have hown : s''.seg.own = c.s.seg.own := heapBase_own hres
    have hrows : s''.seg.rows = c.s.seg.rows := heapBase_rows hres
    have hb : b < 2 ^ 32 := by have := (g 27).isLt; rw [← h27b]; omega
    have hA' := PutKit.at2_withP (P' := fun g m ↦ PF (X c (.heap p) dst nbits floor) fr s''
      (fun _ ↦ True) g m ∧ g 35 = BitVec.ofNat 64 nbits) hA ⟨hPF, h35⟩
    have hniche : nicheC.eval (afterHB.envAt k g st.data) = false := by
      rw [nicheC_eval h27]; simp
    have hrun := runHC_eval (j := 35) (env := afterHB.envAt k g st.data) h27b h35 hb T.nb32
    refine hA.walk T.hp wAfterHB ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
        trivial⟩
    · have h : nicheC.eval (afterHB.envAt k g st.data) = true := hcd.1
      rw [hniche] at h
      cases h
    · -- The run past `MAX_CELLS`: `errB`, `OutOfMemory`.
      have h : (runHC 35).eval (afterHB.envAt k g st.data) = true := hcd.1
      rw [hrun] at h
      have hB := frame_edge (B := errB) (σ := σOom) (P' := fun g m ↦
        PF (X c (.heap p) dst nbits floor) fr s'' (fun _ ↦ True) g m ∧
          (g 49).toNat % 2 ^ 32 = 6) T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA' (fun h ↦ h.1) hown
        (lookup_none (ks := [49]) rfl (by decide)) ok_BRun.1
        (by rw [List.append_nil]; exact ok_BRun.2) (by decide) hm hpc fun h ↦ ⟨h, oom49⟩
      exact errB_done T hown hrows (bits_heap_run_err hp hres (of_decide_eq_true h)) (by decide)
        (by decide) hB
    · -- The hint again.
      have h : (runHC 35).eval (afterHB.envAt k g st.data) = false := hcd.1
      rw [hrun] at h
      have hbb : b + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h)
      have ho := ObsKit.ogh hPF.1
      have h49 : gOf σBR (afterHB.envAt k g st.data) 49 = BitVec.ofNat 64 b := by
        show (Sym.un (.bytes 4 4) .W64 (.var 27)).eval (afterHB.envAt k g st.data) = _
        rw [bytes_eval]
        show BitVec.ofNat 64 ((g 27).toNat / 2 ^ (8 * 4) % 2 ^ 32) = _
        rw [show (8 : Nat) * 4 = 32 from rfl, h27b, Nat.mod_eq_of_lt hb]
      have hB := hintF_leaf (B := reHB) (σ := σBR) (j := 50) (n := 24)
        (P' := fun g m ↦ PF (X c (.heap p) dst nbits floor) fr s'' (fun _ ↦ True) g m ∧
          g 49 = BitVec.ofNat 64 b)
        T.L T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA'
        (fun h ↦ h.1) hown (lookup_none (ks := [49]) rfl (by decide))
        (by rw [gOf_nk rfl]; exact ho.q) ok_BR.1 (by rw [List.append_nil]; exact ok_BR.2)
        (by decide) hm hpc fun h ↦ ⟨h, h49⟩
      exact (reHB_run T hown hbb hB).mono fun _ h ↦
        .inr ⟨b, s'', bits_heap_ok hp hres hbb, hown, hrows, hbb, h⟩
  | error f =>
    rw [hres] at hPHB
    obtain ⟨s'', hrows, hown, hPF, t, ht, ht23⟩ := hPHB
    have hA' := PutKit.at2_withP (P' := PF (X c (.heap p) dst nbits floor) fr s'' (fun _ ↦ True))
      hA hPF
    have hniche : nicheC.eval (afterHB.envAt k g st.data) = true := by
      rw [nicheC_eval ht]; rcases ht23 with rfl | rfl <;> decide
    refine hA.walk T.hp wAfterHB ⟨trivial, trivial, trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_, trivial⟩
    · -- `heap_base`'s fault: `errB`, its tag.
      have h49 : (gOf σHBF (afterHB.envAt k g st.data) 49).toNat % 2 ^ 32 = t := by
        show ((Sym.un (.bytes 0 4) .W64 (.var 27)).eval (afterHB.envAt k g st.data)).toNat %
          2 ^ 32 = t
        rw [bytes_eval]
        show (BitVec.ofNat 64 ((g 27).toNat / 2 ^ (8 * 0) % 2 ^ 32)).toNat % 2 ^ 32 = t
        rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, ht,
          toNat_ofNat_lt (by rcases ht23 with rfl | rfl <;> decide)]
        rcases ht23 with rfl | rfl <;> decide
      have hB := frame_edge (B := errB) (σ := σHBF) (P' := fun g m ↦
        PF (X c (.heap p) dst nbits floor) fr s'' (fun _ ↦ True) g m ∧
          (g 49).toNat % 2 ^ 32 = t)
        T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA' id hown (lookup_none (ks := [49]) rfl (by decide))
        ok_BErr.1 ok_BErr.2 (by decide) hm hpc fun h ↦ ⟨h, h49⟩
      exact errB_done T hown hrows (bits_heap_err hp hres)
        (by rcases ht23 with rfl | rfl <;> decide) (by rcases ht23 with rfl | rfl <;> decide) hB
    · have h : nicheC.eval (afterHB.envAt k g st.data) = false := hcd.2.1
      rw [hniche] at h
      cases h
    · have h : nicheC.eval (afterHB.envAt k g st.data) = false := hcd.2.1
      rw [hniche] at h
      cases h

/-! ## The entry -/

/-- **From the handler's entry**: the bits' base on the stack or through `heap_base`, to the read
loop's head or the word's end, or the handler's end with the model's fault (`FrontOut`). -/
theorem entry_run (T : FCtx k c bits dst nbits floor) :
    Eventually (step1 Host.exe) (FrontOut k c bits dst nbits floor)
      ⟨c.m0, Host.addrOf (k + 1076)⟩ := by
  set gE' := PutKit.gE XX
  have hA : At2 k c.m0 8 (Out c) NoH entry (ObsKit.PE c 0 (fs bits dst nbits floor) fr) gE'
      ⟨c.m0, Host.addrOf (k + 1076)⟩ :=
    ObsKit.entry_at (k := k) T.H (by simp) entry_shape
  have hP := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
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
  have htag := tagC_eval h63 T.tag32
  have hrun := runC_eval h55 h64 h61 hoff hnb (by omega)
  have hzero := zeroC_eval h61 hnb
  have hcell := cellC_eval h55 h64 hoff (by omega)
  have stack_of : tagC.eval (entry.envAt k gE' c.m0) = true → ∃ b, bits = .stack b := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact ⟨b, rfl⟩
    | heap q => exact absurd h (by simp [bitsTag])
  have heap_of : tagC.eval (entry.envAt k gE' c.m0) = false → ∃ q, bits = .heap q := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact absurd h (by simp [bitsTag])
    | heap q => exact ⟨q, rfl⟩
  have toErrB : ∀ {f : Fault}, bitsBaseS (M := SegMem GPow) c.fp bits nbits c.s = .error f →
      ∀ {S : SState} {st' : MachineState}, edgeOk2 σOom entry errB 2 S [] = true →
      Match (entry.envAt k gE' c.m0) S st'.data → st'.pc = Host.addrOf (k + errB.i) →
      Eventually (step1 Host.exe) (FrontOut k c bits dst nbits floor) st' :=
    fun {f} hb {S st'} hok hm hpc ↦ errB_done T rfl rfl hb (by decide) (by decide)
      (frame_edge (B := errB) (σ := σOom) (P' := fun g m ↦ PF XX fr c.s (fun _ ↦ True) g m ∧
        (g 49).toNat % 2 ^ 32 = 6) T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h) rfl
        (lookup_none (ks := [49]) rfl (by decide)) hok
        (by rw [List.append_nil]; exact ok_entryErr.2.2) (by decide) hm hpc fun h ↦ ⟨h, oom49⟩)
  refine hA.walk T.hp wEntry ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- A stack run past `MAX_CELLS`: `errB`.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.1
    have h : runC.eval (entry.envAt k gE' c.m0) = true := hcd.1
    rw [hrun] at h
    simp only [bitsOff] at h
    exact toErrB (bits_stack_err (of_decide_eq_true h)) ok_entryErr.1 hm hpc
  · -- `nbits = 0` on the stack: the word's end.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.2.1
    have h : runC.eval (entry.envAt k gE' c.m0) = false := hcd.2.1
    rw [hrun] at h
    simp only [bitsOff] at h
    have hz : zeroC.eval (entry.envAt k gE' c.m0) = true := hcd.1
    rw [hzero] at hz
    have hbb : c.fp + b + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h)
    have hB := frame_edge (B := ends) (σ := [])
      (P' := PF (X c (.stack b) dst nbits floor) fr c.s fun _ ↦ True) T.L rfl rfl ⟨rfl, rfl, rfl⟩
      rfl hA (fun h ↦ h) rfl (lookup_none (ks := []) rfl (by decide)) ok_entryEnds.1
      ok_entryEnds.2 (by decide) hm hpc id
    exact .done _ (.inr ⟨c.fp + b, c.s, bits_stack_ok hbb, rfl, rfl, hbb,
      .inr ⟨of_decide_eq_true hz, ends_at T.H.toHFrame hB⟩⟩)
  · -- The stack's run: the loop's head.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.2.1
    have h : runC.eval (entry.envAt k gE' c.m0) = false := hcd.2.1
    rw [hrun] at h
    simp only [bitsOff] at h
    have hbb : c.fp + b + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h)
    have hz : zeroC.eval (entry.envAt k gE' c.m0) = false := hcd.1
    rw [hzero] at hz
    have hn0 : 0 < nbits := Nat.pos_of_ne_zero (of_decide_eq_false hz)
    have hB := frame_edge (B := head) (σ := σS)
      (P' := PF (X c (.stack b) dst nbits floor) fr c.s fun _ ↦ True) T.L rfl rfl ⟨rfl, rfl, rfl⟩
      rfl hA (fun h ↦ h) rfl (lookup_none (ks := [35, 49]) rfl (by decide)) ok_entryHead.1
      ok_entryHead.2 (by decide) hm hpc id
    refine .done _ (.inr ⟨c.fp + b, c.s, bits_stack_ok hbb, rfl, rfl, hbb,
      .inl ⟨hn0, head_at T.H.toHFrame hB (u32_eval h61 hnb) hnb ?_
        (by unfold maxCells at hbb; omega)⟩⟩)
    show (Sym.un .trunc .W32 offS).eval (entry.envAt k gE' c.m0) = _
    exact trunc_ofNat (offS_eval h55 h64 hoff) (by unfold maxCells at hbb; omega)
  · -- The heap pointer's cell past `MAX_CELLS`: `errB`.
    obtain ⟨q, rfl⟩ := heap_of hcd.2.1
    have h : cellC.eval (entry.envAt k gE' c.m0) = true := hcd.1
    rw [hcell] at h
    have hge : maxCells ≤ c.fp + q := by
      simp only [bitsOff, Bool.not_eq_true'] at h
      exact Nat.le_of_not_lt (of_decide_eq_false h)
    exact toErrB (bits_heap_cell_err hge) ok_entryErr.2.1 hm hpc
  · -- `heap_base`.
    obtain ⟨q, rfl⟩ := heap_of hcd.2.1
    have h : cellC.eval (entry.envAt k gE' c.m0) = false := hcd.1
    rw [hcell] at h
    have hq : c.fp + q < maxCells := by
      simp only [bitsOff, Bool.not_eq_false'] at h
      exact of_decide_eq_true h
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_entryHB
    refine (heapBase_leaf (B := afterHB) (cell := c.fp + q) T.hHB T.L (restA := [(50, 24)]) rfl
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hP rfl (hint_mapped T.H.toHandlerPre rfl ho.q)
      ⟨104, by decide, by decide⟩ (lookup_none (ks := [35]) rfl (by decide)) hok hlim hcov hrsp
      hrdi hrsi hrdx ?_ hm hpc (R := fun g' ↦ g' 35 = BitVec.ofNat 64 nbits)
      fun d2 ↦ ?_).bind fun st2 h2 ↦ ?_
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
