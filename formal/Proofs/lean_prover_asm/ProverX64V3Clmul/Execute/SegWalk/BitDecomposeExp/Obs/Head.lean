module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Cell
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs.Model
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Observe

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), past `bounded_dlog`: the bits' base

From the hint read again after `bounded_dlog` (`hintH`, the logarithm `n` at `48(%rsp)` and
`24(%rsp)`): the bits' base on the stack or through `heap_base` (`afterHB`, then the hint again at
`reHB`), to the loop's head (`headO`, `Body.HeadAt`, then `Body.loop_run`), the next hint when
`nbits = 0` (250), or the shared `ExecError::new` (`errB`, the fault's tag in ghost `49`) and the
error exit 9580.

- `TCtx`: the handler's facts past the value's cell: its code, its callees, the hint's fields, the
  cell below `MAX_CELLS`, `nbits < 81`;
- `errB_run`: from `errB`, the error exit 9580;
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
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (Done err_done next_done hint_val gOf_nk frame_edge
  err_leafG err_exit PHB heapBase_leaf heapBase_own heapBase_rows tagC runC zeroC cellC nicheC
  runHC tagC_eval runC_eval zeroC_eval cellC_eval nicheC_eval runHC_eval offH_eval bytes_eval
  trunc_toNat bits_stack_ok bits_stack_err bits_heap_cell_err bits_heap_err bits_heap_ok
  bits_heap_run_err)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS heapBaseS inK)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)
open LeanVM.Parameters (K)

@[expose] public section

/-- **The handler's facts past the value's cell**: its code placed, its callees' contracts
(`bounded_dlog`'s with the stack `Sd` below its frame), the hint's fields, the cell below
`MAX_CELLS`, `nbits < 81` (the loop's bound). -/
structure TCtx [Host] (k : Nat) (c : HCtx) (Sd value : Nat) (bits : Exec.BitsDest) (nbits : Nat) :
    Prop where
  hp : Placed code k
  hE : ExecErrorNewSpec c.rt c.S
  hO : OverSpec c.rt c.S
  hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    c.rt c.S
  hSp : SpreadSpec c.rt c.S
  hHB : HeapBaseSpec c.rt c.S
  hD : DlogSpec c.rt Sd
  hSd : Sd + dlogFrame = c.S
  H : ObsKit.OPre c 24 (fs value bits nbits)
  ht : c.fp + value < maxCells
  hnb : nbits < 81

/-- **The logarithm's lanes** at `48(%rsp)` and `24(%rsp)`: ghosts `28`, `29`. -/
def NF (n : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 28).toNat = n % 2 ^ 64 ∧ (g 29).toNat = n / 2 ^ 64

end

public section

variable [Host] {k : Nat} {c : HCtx} {Sd value nbits : Nat} {bits : Exec.BitsDest}

local notation "XX" => X c value bits nbits
local notation "RES" => bitDecomposeExpM c.fp value bits nbits c.s

/-! ## The hint's fields -/

namespace TCtx

variable (T : TCtx k c Sd value bits nbits)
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
theorem errB_run (T : TCtx k c Sd value bits nbits) {s' : SegMem GPow} {Q : SegHdrs → Prop}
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
theorem errB_done (T : TCtx k c Sd value bits nbits) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hso : s'.seg.own = c.s.seg.own) (hrows : s'.seg.rows = c.s.seg.rows) {f : Fault}
    (hres : RES = .error f) {tag : Nat} (htag : tag < 2 ^ 32) (h5 : tag ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH errB
      (fun g m ↦ PF XX fr s' Q g m ∧ (g 49).toNat % 2 ^ 32 = tag) g st) :
    Eventually (step1 Host.exe) (Done k c (fw c) RES) st :=
  (errB_run T hso htag h5 hA).mono fun _ h ↦ h.elim
    (fun h ↦ err_done (by decide) (by decide) h.1 hres hrows h.2) fun h ↦ .inr (.inr h)

/-- `OutOfMemory`'s tag, ghost `49` at `errB` from a leaf that sets it to `6`. -/
theorem oom49 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} :
    (gOf σOom (A.envAt k g d) 49).toNat % 2 ^ 32 = 6 := rfl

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
theorem head_run (T : TCtx k c Sd value bits nbits) {s1 : SegMem GPow} {Q : SegHdrs → Prop}
    (hown : s1.seg.own = c.s.seg.own) {bb n : Nat} (hbb : bb + nbits ≤ maxCells) (hn0 : 0 < nbits)
    (hn : n < 2 ^ 128) (hres : RES = .ok (putEachSeg s1 bb (Body.bitF n) nbits))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH headO (PF XX fr s1 Q) g st) (hN : NF n g)
    (h35 : g 35 = BitVec.ofNat 64 nbits) (h49 : g 49 = BitVec.ofNat 64 bb) :
    Eventually (step1 Host.exe) (Done k c (fw c) RES) st :=
  (Body.loop_run T.hp T.hO T.hG T.hSp T.H.toHFrame hown T.hnb hbb hn hn0
    (head_at T.H.toHFrame hA hN hn h35 T.nb32 h49 (by unfold maxCells at hbb; omega))).mono
    fun _ h ↦ h.elim (fun h ↦ .inl ⟨h.1, _, hres, h.2⟩) fun h ↦ .inr (.inr h)

/-- **At the next hint** with the machine stepped to `s'`, the model's result `s'`. -/
theorem next_end (T : TCtx k c Sd value bits nbits) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k c.m0 8 (Out c) NoH exitNext (PF XX fr s' Q) g st) (hres : RES = .ok s')
    (hpc : st.pc = Host.addrOf (k + 250)) : Done k c (fw c) RES st :=
  .inl ⟨hpc, s', hres, next_done T.H.toHFrame T.L.frIn rfl (by decide) (by decide) dirty_ok hB⟩

omit [Host] in
/-- A ghost's low half, a `u32` below `2^32`. -/
theorem trunc_ofNat [Kraken.Labels] {env : Env} {s : Sym} {b : Nat}
    (h : s.eval env = BitVec.ofNat 64 b) (hb : b < 2 ^ 32) :
    (Sym.un .trunc .W32 s).eval env = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (s.eval env)).toNat = _
  rw [trunc_toNat, h, toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt hb

/-! ## The hint again after `heap_base` -/

/-- **From the hint read again after `heap_base`** (`reHB`), the heap's base `b` (ghost 49), the
machine `s''` after `heap_base`: the next hint, or the loop. -/
theorem reHB_run (T : TCtx k c Sd value bits nbits) {s'' : SegMem GPow}
    (hown : s''.seg.own = c.s.seg.own) {b n : Nat} (hbb : b + nbits ≤ maxCells) (hn : n < 2 ^ 128)
    (hres : RES = .ok (putEachSeg s'' b (Body.bitF n) nbits)) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH reHB (fun g m ↦ PF XX fr s'' (fun _ ↦ True) g m ∧ NF n g ∧
      g 49 = BitVec.ofNat 64 b) g st) :
    Eventually (step1 Host.exe) (Done k c (fw c) RES) st := by
  obtain ⟨hP, hN, h49⟩ := hA.p
  have hg := hP.1
  have ho := ObsKit.ogh hg
  have h8 := hint_val T.H.toHandlerPre (B := reHB) rfl hdirty hA hg.base hg.sa ho.q T.w8
    (by decide)
  refine hA.walk T.hp wReHB ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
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
    refine head_run T hown hbb hn0 hn hres hB
      ⟨by rw [gOf_nk (i := 28) rfl]; exact hN.1, by rw [gOf_nk (i := 29) rfl]; exact hN.2⟩
      h8 ?_
    show (Sym.un .trunc .W32 (.var 49)).eval (reHB.envAt k g st.data) = _
    exact trunc_ofNat h49 (by unfold maxCells at hbb; omega)

/-! ## `heap_base`'s return -/

/-- **Back from `heap_base`** of the pointer's cell `fp + p`, below `MAX_CELLS`: the error exit
9580 on its fault or the run past `MAX_CELLS`, else the hint read again. -/
theorem afterHB_run {p : Nat} (T : TCtx k c Sd value (.heap p) nbits) (hp : c.fp + p < maxCells)
    {n : Nat} (hn : n < 2 ^ 128) {x : K}
    (hk : inK (c.s.observe (c.fp + value)).1.word = .ok x)
    (hdl : LeanVM.Prover.Exec.boundedDlog x nbits = some n) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterHB (fun g m ↦
      PHB (X c value (.heap p) nbits) fr (so (X c value (.heap p) nbits)) (c.fp + p) g m ∧
        NF n g ∧ g 35 = BitVec.ofNat 64 nbits) g st) :
    Eventually (step1 Host.exe)
      (Done k c (fw c) (bitDecomposeExpM c.fp value (.heap p) nbits c.s)) st := by
  obtain ⟨hPHB, hN, h35⟩ := hA.p
  unfold PHB at hPHB
  cases hres : heapBaseS (M := SegMem GPow) (c.fp + p) (so (X c value (.heap p) nbits)) with
  | ok q =>
    obtain ⟨b, s''⟩ := q
    rw [hres] at hPHB
    obtain ⟨hPF, h27, h27b, -⟩ := hPHB
    have hown : s''.seg.own = c.s.seg.own := (heapBase_own hres).trans so_seg_own
    have hrows : s''.seg.rows = c.s.seg.rows := (heapBase_rows hres).trans so_rows
    have hb : b < 2 ^ 32 := by have := (g 27).isLt; rw [← h27b]; omega
    have hA' := PutKit.at2_withP (P' := fun g m ↦ PF (X c value (.heap p) nbits) fr s''
      (fun _ ↦ True) g m ∧ NF n g ∧ g 35 = BitVec.ofNat 64 nbits) hA ⟨hPF, hN, h35⟩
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
      have hres' := bde_err T.ht hk hdl (bits_heap_run_err hp hres (of_decide_eq_true h))
      have hB := frame_edge (B := errB) (σ := σOom) (P' := fun g m ↦ PF (X c value (.heap p) nbits)
        fr s'' (fun _ ↦ True) g m ∧ (g 49).toNat % 2 ^ 32 = 6) T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl
        hA' (fun h ↦ h.1) hown (lookup_none (ks := [49]) rfl (by decide)) ok_BRun.1
        (by rw [List.append_nil]; exact ok_BRun.2) (by decide) hm hpc fun h ↦ ⟨h, oom49⟩
      exact errB_done T hown hrows hres' (by decide) (by decide) hB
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
        (P' := fun g m ↦ PF (X c value (.heap p) nbits) fr s'' (fun _ ↦ True) g m ∧ NF n g ∧
          g 49 = BitVec.ofNat 64 b)
        T.L T.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA'
        (fun h ↦ h.1) hown (lookup_none (ks := [49]) rfl (by decide))
        (by rw [gOf_nk rfl]; exact ho.q) ok_BR.1 (by rw [List.append_nil]; exact ok_BR.2)
        (by decide) hm hpc fun h ↦ ⟨h, ⟨by rw [gOf_nk (i := 28) rfl]; exact hN.1,
          by rw [gOf_nk (i := 29) rfl]; exact hN.2⟩, h49⟩
      exact reHB_run T hown hbb hn (bde_ok T.ht hk hdl (bits_heap_ok hp hres hbb)) hB
  | error f =>
    rw [hres] at hPHB
    obtain ⟨s'', hrows0, hown0, hPF, t, ht, ht23⟩ := hPHB
    have hown : s''.seg.own = c.s.seg.own := hown0.trans so_seg_own
    have hrows : s''.seg.rows = c.s.seg.rows := hrows0.trans so_rows
    have hres' := bde_err T.ht hk hdl (bits_heap_err (nbits := nbits) hp hres)
    have hA' := PutKit.at2_withP (P' := PF (X c value (.heap p) nbits) fr s'' (fun _ ↦ True))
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
        PF (X c value (.heap p) nbits) fr s'' (fun _ ↦ True) g m ∧ (g 49).toNat % 2 ^ 32 = t)
        T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA' id hown (lookup_none (ks := [49]) rfl (by decide))
        ok_BErr.1 ok_BErr.2 (by decide) hm hpc fun h ↦ ⟨h, h49⟩
      exact errB_done T hown hrows hres' (by rcases ht23 with rfl | rfl <;> decide)
        (by rcases ht23 with rfl | rfl <;> decide) hB
    · have h : nicheC.eval (afterHB.envAt k g st.data) = false := hcd.2.1
      rw [hniche] at h
      cases h
    · have h : nicheC.eval (afterHB.envAt k g st.data) = false := hcd.2.1
      rw [hniche] at h
      cases h

/-! ## The hint again after `bounded_dlog` -/

/-- **From the hint read again after `bounded_dlog`** (`hintH`), the logarithm `n`: the stack's
run or `heap_base`, then the loop, the next hint or the error exit 9580. -/
theorem hintH_run (T : TCtx k c Sd value bits nbits) {n : Nat} (hn : n < 2 ^ 128) {x : K}
    (hk : inK (c.s.observe (c.fp + value)).1.word = .ok x)
    (hdl : LeanVM.Prover.Exec.boundedDlog x nbits = some n) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hintH (fun g m ↦ PF XX fr (so XX) (fun _ ↦ True) g m ∧ NF n g)
      g st) :
    Eventually (step1 Host.exe) (Done k c (fw c) RES) st := by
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
  have htag := tagC_eval (env := hintH.envAt k g st.data) h12 T.tag32
  have hrun := runC_eval h55 h16 h8 (by omega)
  have hzero := zeroC_eval h8 hnb
  have hcell := cellC_eval h55 h16 (by omega)
  have stack_of : tagC.eval (hintH.envAt k g st.data) = true → ∃ b, bits = .stack b := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact ⟨b, rfl⟩
    | heap q => exact absurd h (by simp [bitsTag])
  have heap_of : tagC.eval (hintH.envAt k g st.data) = false → ∃ q, bits = .heap q := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact absurd h (by simp [bitsTag])
    | heap q => exact ⟨q, rfl⟩
  have toErrB : ∀ {f : Fault}, RES = .error f → ∀ {S : SState} {st' : MachineState},
      edgeOk2 σOom hintH errB 2 S [] = true → Match (hintH.envAt k g st.data) S st'.data →
      st'.pc = Host.addrOf (k + errB.i) → Eventually (step1 Host.exe) (Done k c (fw c) RES) st' :=
    fun {f} hres {S st'} hok hm hpc ↦ errB_done T so_seg_own so_rows hres (by decide) (by decide)
      (frame_edge (B := errB) (σ := σOom) (P' := fun g m ↦ PF XX fr (so XX) (fun _ ↦ True) g m ∧
        (g 49).toNat % 2 ^ 32 = 6) T.L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
        (lookup_none (ks := [49]) rfl (by decide)) hok
        (by rw [List.append_nil]; exact ok_HE.2.2) (by decide) hm hpc fun h ↦ ⟨h, oom49⟩)
  refine hA.walk T.hp wHintH ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- A stack run past `MAX_CELLS`: `errB`.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.1
    have h : runC.eval (hintH.envAt k g st.data) = true := hcd.1
    rw [hrun] at h
    simp only [bitsOff] at h
    exact toErrB (bde_err T.ht hk hdl (bits_stack_err (of_decide_eq_true h))) ok_HE.1 hm hpc
  · -- `nbits = 0` on the stack: the next hint.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.2.1
    have h : runC.eval (hintH.envAt k g st.data) = false := hcd.2.1
    rw [hrun] at h
    simp only [bitsOff] at h
    have hz : zeroC.eval (hintH.envAt k g st.data) = true := hcd.1
    rw [hzero] at hz
    have h0 : nbits = 0 := of_decide_eq_true hz
    have hres := bde_ok T.ht hk hdl (bits_stack_ok (Nat.le_of_not_lt (of_decide_eq_false h)))
    have hB := frame_edge (B := exitNext) (σ := [])
      (P' := PF (X c value (.stack b) nbits) fr (so (X c value (.stack b) nbits)) fun _ ↦ True) T.L
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
      (lookup_none (ks := []) rfl (by decide)) ok_HX.1 ok_HX.2 (by decide) hm hpc id
    refine .done _ (next_end T hB ?_ hpc)
    rw [hres, h0]
    rfl
  · -- The stack's run: the loop.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.2.1
    have h : runC.eval (hintH.envAt k g st.data) = false := hcd.2.1
    rw [hrun] at h
    simp only [bitsOff] at h
    have hbb : c.fp + b + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h)
    have hz : zeroC.eval (hintH.envAt k g st.data) = false := hcd.1
    rw [hzero] at hz
    have hn0 : 0 < nbits := Nat.pos_of_ne_zero (of_decide_eq_false hz)
    have hB := frame_edge (B := headO) (σ := σHS)
      (P' := PF (X c value (.stack b) nbits) fr (so (X c value (.stack b) nbits)) fun _ ↦ True) T.L
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_seg_own
      (lookup_none (ks := [35, 49]) rfl (by decide)) ok_HH.1 ok_HH.2 (by decide) hm hpc id
    refine head_run T (so_seg_own (X := X c value (.stack b) nbits)) (bb := c.fp + b) hbb hn0 hn
      (bde_ok T.ht hk hdl (bits_stack_ok hbb)) hB
      ⟨by rw [gOf_nk (i := 28) rfl]; exact hN.1, by rw [gOf_nk (i := 29) rfl]; exact hN.2⟩
      h8 ?_
    show (Sym.un .trunc .W32 ObsKit.offH).eval (hintH.envAt k g st.data) = _
    exact trunc_ofNat (offH_eval h55 h16) (by unfold maxCells at hbb; omega)
  · -- The heap pointer's cell past `MAX_CELLS`: `errB`.
    obtain ⟨q, rfl⟩ := heap_of hcd.2.1
    have h : cellC.eval (hintH.envAt k g st.data) = true := hcd.1
    rw [hcell] at h
    have hge : maxCells ≤ c.fp + q := by
      simp only [bitsOff, Bool.not_eq_true'] at h
      exact Nat.le_of_not_lt (of_decide_eq_false h)
    exact toErrB (bde_err T.ht hk hdl (bits_heap_cell_err hge)) ok_HE.2.1 hm hpc
  · -- `heap_base`.
    obtain ⟨q, rfl⟩ := heap_of hcd.2.1
    have h : cellC.eval (hintH.envAt k g st.data) = false := hcd.1
    rw [hcell] at h
    have hq : c.fp + q < maxCells := by
      simp only [bitsOff, Bool.not_eq_false'] at h
      exact of_decide_eq_true h
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_HB
    refine (heapBase_leaf (B := afterHB) (cell := c.fp + q) T.hHB T.L (restA := [(50, 24)]) rfl
      rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA hP so_seg_own (hint_mapped T.H.toHandlerPre rfl ho.q)
      ⟨104, by decide, by decide⟩ (lookup_none (ks := [35]) rfl (by decide)) hok hlim hcov hrsp
      hrdi hrsi hrdx ?_ hm hpc (R := fun g' ↦ NF n g' ∧ g' 35 = BitVec.ofNat 64 nbits)
      fun d2 ↦ ⟨⟨by rw [ObsKit.gC_hb (by decide) (by decide) rfl]; exact hN.1,
        by rw [ObsKit.gC_hb (by decide) (by decide) rfl]; exact hN.2⟩, h8⟩).bind
      fun st2 h2 ↦ ?_
    · have hq' : c.fp + q < 268435456 := hq
      rw [offH_eval h55 h16, BitVec.toNat_setWidth, toNat_ofNat_lt (by simp only [bitsOff]; omega)]
      exact Nat.mod_eq_of_lt (by simp only [bitsOff]; omega)
    · rcases h2 with h2 | h2
      · exact afterHB_run T hq hn hk hdl h2
      · exact .done _ (.inr (.inr h2))

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Obs
