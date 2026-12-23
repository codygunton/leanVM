module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Entry
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.HeapBase
public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Setup

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), to the loop: the bits' base

From the observe done (`obs`, `GetKit.OD`): the hint read again (`hintR`), the bits' base on the
stack or through `heap_base` (`afterHB`, then the hint again at `reHB`), to the loop's head
(`headO`, `HeadAt`, then `Body.loop_run`), the next hint when `nbits = 0` (250), or the shared
`ExecError::new` (from `errH` or after `heap_base`'s fault) and the error exit 9580.

- `BCtx`: the handler's facts past the value's cell and the panic;
- `head_at`, `next_done`, `err2_tail`, `errH_run`: the head's `HeadAt`, the next hint's
  `HandlerNext`, the error exit 9580;
- `head_run`, `reHB_run`, `afterHB_run`, `hintR_run`: from the loop's head, the hint read again
  after `heap_base`, `heap_base`'s return and the hint read again after the observe, the handler's
  end (`Done`);
- `obs_run`: from the observe done, the handler's end.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt ult_ofNat sub8_add
  frameBytes)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF LPre Shape AtP WP Stepped KeptG gE
  regions_rs base_rs base2 cut_word frame_leaf hintF_leaf lookup_none trunc_eval)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (errExits kept PutStep putEachSeg)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OW OD so sl)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (QE PHB err_leafG err_exitG wp_W hint_same hint_load
  heapBase_leaf heapBase_own heapBase_rows bits_stack_ok bits_stack_err bits_heap_cell_err
  bits_heap_err bits_heap_ok bits_heap_run_err)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (eq64)
open ProverAsm.Model.Execute (Fault maxCells bitsBaseS heapBaseS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- **The handler's facts past the value's cell**: its code placed, its callees' contracts, the
hint's fields, the cell below `MAX_CELLS`, `nbits ≤ 192`. -/
structure BCtx [Host] (k : Nat) (c : HCtx) (value : Nat) (bits : Exec.BitsDest) (nbits : Nat) :
    Prop where
  hp : Placed code k
  hE : ExecErrorNewSpec c.rt c.S
  hO : OverSpec c.rt c.S
  hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    c.rt c.S
  hSp : SpreadSpec c.rt c.S
  hHB : HeapBaseSpec c.rt c.S
  H : ObsKit.OPre c 24 (fsB value bits nbits)
  ht : c.fp + value < maxCells
  hnb : nbits ≤ 192

/-- The hint's tag test (`cmpl $1, 12(%rax)`). -/
def tagC : SBool := (SBool.cmp .eq .W32 (.load 2 12 4) (.lit 1)).not

/-- The stack run's end, `fp + base + nbits`. -/
def runS : Sym := .bin .add .W64 (.bin .add .W64 (.var 55) (.load 2 16 4)) (.load 2 8 4)

/-- The stack run past `MAX_CELLS` (`ja`). -/
def runC : SBool :=
  (SBool.cmp .ult .W64 runS (.lit 268435456)).not.and (SBool.cmp .eq .W64 runS (.lit 268435456)).not

/-- `nbits = 0` (`testl %ebx, %ebx`). -/
def zeroC : SBool := SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 8 4) (.load 2 8 4)) (.lit 0)

/-- The heap pointer's cell past `MAX_CELLS` (`jae`). -/
def cellC : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.var 55) (.load 2 16 4)) (.lit 268435456)).not

/-- `heap_base`'s result an error (`cmpl $-1, %eax`). -/
def nicheC : SBool :=
  (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 27)) (.lit 18446744073709551615)).not

/-- The heap run's end, `base + nbits`. -/
def runH : Sym := .bin .add .W64 (.un (.bytes 4 4) .W64 (.var 27)) (.var 29)

/-- The heap run past `MAX_CELLS` (`ja`). -/
def runHC : SBool :=
  (SBool.cmp .ult .W64 runH (.lit 268435456)).not.and (SBool.cmp .eq .W64 runH (.lit 268435456)).not

end

public section

/-! ## The tests -/

theorem add64 (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ofNat_add]

/-- A run's end past `MAX_CELLS`, as the code tests it. -/
theorem past_eval {a : Nat} (ha : a < 2 ^ 64) :
    (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 268435456) &&
      !CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 268435456)) =
      decide (maxCells < a) := by
  rw [ult_ofNat ha (by decide), eq64 ha (by decide)]
  show _ = decide (268435456 < a)
  by_cases h1 : a < 268435456 <;> by_cases h2 : a = 268435456 <;> simp [h1, h2] <;> omega

variable [Kraken.Labels] {env : Env}

theorem tagC_eval {t : Nat} (h : env.load 2 12 4 = BitVec.ofNat 64 t) (ht : t < 2 ^ 32) :
    tagC.eval env = !decide (t = 1) := by
  simp only [tagC, SBool.eval, Sym.eval, h]
  rw [eq32 (low32_ofNat _) (low32_ofNat _) ht (by decide)]

theorem runC_eval {a b n : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h16 : env.load 2 16 4 = BitVec.ofNat 64 b) (h8 : env.load 2 8 4 = BitVec.ofNat 64 n)
    (hlt : a + b + n < 2 ^ 64) : runC.eval env = decide (maxCells < a + b + n) := by
  simp only [runC, runS, SBool.eval, Sym.eval, h55, h16, h8, add64]
  exact past_eval hlt

theorem zeroC_eval {n : Nat} (h8 : env.load 2 8 4 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    zeroC.eval env = decide (n = 0) := by
  simp only [zeroC, SBool.eval, Sym.eval, h8]
  refine eq32 ?_ (low32_ofNat 0) hn (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.and_self, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

theorem cellC_eval {a b : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 a)
    (h16 : env.load 2 16 4 = BitVec.ofNat 64 b) (hlt : a + b < 2 ^ 64) :
    cellC.eval env = !decide (a + b < maxCells) := by
  simp only [cellC, SBool.eval, Sym.eval, h55, h16, add64]
  rw [ult_ofNat hlt (by decide)]
  rfl

theorem bytes_eval (j o : Nat) :
    (Sym.un (.bytes o 4) .W64 (.var j)).eval env =
      BitVec.ofNat 64 ((env.vars j).toNat / 2 ^ (8 * o) % 2 ^ 32) := rfl

theorem nicheC_eval {t : Nat} (h : (env.vars 27).toNat % 2 ^ 32 = t) :
    nicheC.eval env = !decide (t = 2 ^ 32 - 1) := by
  have ht : t < 2 ^ 32 := h ▸ Nat.mod_lt _ (by decide)
  simp only [nicheC, SBool.eval]
  rw [bytes_eval, Nat.mul_zero, Nat.pow_zero, Nat.div_one, h]
  show (!CmpOp.apply .eq .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 18446744073709551615)) = _
  rw [eq32 (low32_ofNat _) (show low .W32 (BitVec.ofNat 64 18446744073709551615) =
    BitVec.ofNat 32 (2 ^ 32 - 1) by decide) ht (by decide)]

theorem runHC_eval {b n : Nat} (h27 : (env.vars 27).toNat / 2 ^ 32 = b)
    (h29 : env.vars 29 = BitVec.ofNat 64 n) (hb : b < 2 ^ 32) (hn : n < 2 ^ 32) :
    runHC.eval env = decide (maxCells < b + n) := by
  simp only [runHC, runH, SBool.eval]
  show (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64
      ((Sym.un (.bytes 4 4) .W64 (.var 27)).eval env) (env.vars 29)) (BitVec.ofNat 64 268435456) &&
    !CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      ((Sym.un (.bytes 4 4) .W64 (.var 27)).eval env) (env.vars 29)) (BitVec.ofNat 64 268435456)) = _
  rw [bytes_eval, show (8 : Nat) * 4 = 32 from rfl, h27, Nat.mod_eq_of_lt hb, h29, add64]
  exact past_eval (by omega)

end

public section

variable [Host] {k : Nat} {c : HCtx} {value : Nat} {bits : Exec.BitsDest} {nbits p : Nat}

/-! ## The ends -/

omit [Host] in
/-- The kept registers' ghosts at a cut built by `mkCut`: R15 the entry's. -/
theorem r15_kept {B : Cut2} (hB : B.S.reg .r15 = some (.var 15)) :
    ∀ r ∈ kept, B.S.reg r = some (.var r.idx) := fun r hr ↦ by
  simp only [kept, List.mem_singleton] at hr
  subst hr
  exact hB

/-- **At the next hint** (the cut `exitNext`) with the machine stepped to `s'`: `HandlerNext`. -/
theorem next_done (H : HFrame c) {s' : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hB : At2 k c.m0 8 (Out c) NoH exitNext
      (PF (X c value bits nbits) fwRs s' Q) g st) :
    HandlerNext c (fw c) kept s' st.data := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hB.p
  have hreg := regions_rs (k := k) (B := exitNext) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (exitNext.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1 : (exitNext.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  exact ⟨exit_endG H hB h0 (by decide) (r15_kept (by decide)) hdf
    (dirty_fw H rfl h0 h1), σ2, h2, tb2, hs.mono fun _ h ↦ wp_W H (fwRs_in H) h⟩

/-- **At the loop's head on entry** (the cut `headO`) with the machine stepped to `s'`, the
observe's word, `nbits` (ghost 29) and the bits' base (ghost 49): `Body.HeadAt` at `j = 0`. -/
theorem head_at (H : HFrame c) {s' : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {bb : Nat}
    (hB : At2 k c.m0 8 (Out c) NoH headO (fun g m ↦ PF (X c value bits nbits) fwRs s' Q g m ∧
      OW (X c value bits nbits) g) g st)
    (h29 : g 29 = BitVec.ofNat 64 nbits) (hn : nbits < 2 ^ 32)
    (h49 : g 49 = BitVec.ofNat 64 bb) (hbb : bb < 2 ^ 32) :
    Body.HeadAt k c s' bb nbits (sl (X c value bits nbits)).1.word 0 st := by
  obtain ⟨⟨hg, hdf, σ2, h2, tb2, hs, -⟩, hw⟩ := hB.p
  have hreg := regions_rs (k := k) (B := headO) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (headO.envAt k g st.data).regions[0]? = some (c.R - 8#64, 2808) := by
    rw [hreg]; rfl
  have h1 : (headO.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hb0 : (headO.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have hb1 : (headO.envAt k g st.data).base 1 = c.sa := Env.base_eq h1
  have hE := exit_endG H hB h0 (by decide) (r15_kept (by decide)) hdf (dirty_fw H rfl h0 h1)
  have word : ∀ (o j x : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ headO.words → (g j).toNat = x →
      8 ≤ o → o ≤ 2800 → WordAt st.data.dmem (c.R + BitVec.ofNat 64 (o - 8)) 8 x :=
    fun o j x hw hx ho1 ho2 ↦ by
      have := cut_word hB hw (x := x) hx (by rw [← hx]; exact lt_of_lt_of_eq (g j).isLt (by decide))
      rwa [hb0, sub8_add _ o (by omega)] at this
  have lane : ∀ (j : Nat) (x : UInt64), g j = x.toBitVec → (g j).toNat = x.toNat :=
    fun j x h ↦ by rw [h]; rfl
  refine ⟨hB.pc, hE.rsp, hdf, hB.m.regs .r13 (.lit 0) (by decide), hE.saved .r15 (by simp [kept]),
    ?_, word 40 29 nbits (by decide) (by rw [h29]; exact toNat_ofNat_lt (by omega)) (by decide)
      (by decide),
    word 1152 49 bb (by decide) (by rw [h49]; exact toNat_ofNat_lt (by omega)) (by decide)
      (by decide),
    word 56 24 _ (by decide) (lane 24 _ hw.1) (by decide) (by decide),
    word 64 25 _ (by decide) (lane 25 _ hw.2.1) (by decide) (by decide),
    word 32 26 _ (by decide) (lane 26 _ hw.2.2) (by decide) (by decide),
    hE.keep, σ2, h2, tb2, hs.mono fun _ h ↦ wp_W H (fwRs_in H) h⟩
  have := cut_word hB (r := 0) (off := 8) (n := 8) (v := .ptr 1 0) (by decide) (x := c.sa.toNat)
    (by
      show ((headO.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (lt_of_lt_of_eq c.sa.isLt (by decide))
  rwa [hb0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at this

/-- **From the cut after the shared `ExecError::new`**: the error exit 9580. -/
theorem err2_tail (hp : Placed code k) (H : HFrame c) {s1 : SegMem GPow} {tag : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterErr2 (PErr c s1 tag (QE c)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 9580) ∧
      ErrOut c (fw c) kept s1 (ErrStored c tag) st'.data) st :=
  hA.walk hp wAfterErr2 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _
    ⟨hpc, (err_exitG (os := [56]) (A := afterErr2) (E := exitErr2) H hA hm hpc ok_EX2.1 ok_EX2.2
      rfl rfl rfl (by decide) (by decide) (by decide)
      fun _ h0 h1 ↦ dirty_fw H rfl h0 h1).2⟩, trivial⟩

/-- **`OutOfMemory` of the bits' run** (`errH`), the machine stepped to `s'`: the shared
`ExecError::new`, the error exit 9580, or a stop entry. -/
theorem errH_run (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S)
    (H : ObsKit.OPre c 24 (fsB value bits nbits)) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hso : s'.seg.own = c.s.seg.own) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH errH (PF (X c value bits nbits) fwRs s' Q) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 9580) ∧
      ErrOut c (fw c) kept s' (ErrStored c 6) st'.data) ∨ AtStop st') st := by
  have hg := hA.p.1
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_ErrH
  refine hA.walk hp wErrH ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (err_leafG (os := [56]) (tag := 6) hE H.toPieceCore (fwRs_in H.toHFrame) (A := errH)
    (B := afterErr2) (restA := []) rfl rfl rfl hA hA.p hso
    (fun r b n hb hr i hi ↦ by
      rw [regions_rs (k := k) (B := errH) (rest := []) rfl, List.getElem?_eq_none (by simp; omega)]
        at hb
      cases hb)
    (ObsKit.ogh hg).prog hm hpc hok hlim (by decide) hcov hrsp hrdi hrcx hrsi htag rfl (by decide)
    (by decide) rfl rfl rfl (by decide)).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | h2
  · exact (err2_tail hp H.toHFrame h2).mono fun _ h ↦ .inl h
  · exact .done _ (.inr h2)


/-! ## The model's ends -/

/-- **The error exit 9580** as the handler's end. -/
theorem err80 {res : Except Fault (SegMem GPow)} {f : Fault} (hres : res = .error f)
    {s' : SegMem GPow} (hrows : s'.seg.rows = c.s.seg.rows) {st : MachineState} {tag : Nat}
    (h : st.pc = Host.addrOf (k + 9580) ∧ ErrOut c (fw c) kept s' (ErrStored c tag) st.data) :
    Done k c res st :=
  err_done (by decide) h.1 hres hrows h.2 fun h ↦ absurd h (by decide)

omit [Host] in
/-- The observe's machine keeps the rows. -/
theorem so_rows : (so (X c value bits nbits)).seg.rows = c.s.seg.rows :=
  (Arith.Back.keeps_observe c.s (c.fp + value)).rows

omit [Host] in
/-- The observe's machine keeps the own ranges. -/
theorem so_own : (so (X c value bits nbits)).seg.own = c.s.seg.own :=
  (Arith.Back.keeps_observe c.s (c.fp + value)).own

omit [Host] in
/-- **The model's result past the value's cell**, the bits' base `bb` on the machine `s1`. -/
theorem res_ok (ht : c.fp + value < maxCells) {bb : Nat} {s1 : SegMem GPow}
    (hb : bitsBaseS (M := SegMem GPow) c.fp bits nbits (so (X c value bits nbits)) = .ok (bb, s1)) :
    bitDecomposeM c.fp value bits nbits c.s =
      .ok (putEachSeg s1 bb (Body.bitF (sl (X c value bits nbits)).1.word) nbits) := by
  have hw : (c.s.observe (c.fp + value)).1 = (sl (X c value bits nbits)).1 :=
    GetKit.observe_fst (X := X c value bits nbits)
  rw [bd_ok (s := c.s) ht hb, hw]
  rfl

/-! ## Edges -/

omit [Host] in
private theorem hdirty : ∀ x ∈ dirtyRs, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272) := by
  decide

/-- **A field of the hint** at a cut over the hint (`hintR`, `reHB`). -/
theorem hint_val (H : HandlerPre c) {B : Cut2} (hrs : B.rs = rsH) (hd : B.dirty = dirtyRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (h17 : g 17 = c.R - 8#64) (h20 : g 20 = c.sa)
    (h50 : g 50 = c.q) {off n v : Nat} (hv : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 off) n v)
    (hn : off + n ≤ hintBytes) : (B.envAt k g st.data).load 2 off n = BitVec.ofNat 64 v :=
  hint_load (by rw [base2 (k := k) (B := B) (j := 50) (n := 24) (hrs.trans rfl)]; exact h50)
    (fun i hi ↦ hint_same H (rest := [(50, 24)]) (hrs.trans rfl)
      (fun x hx ↦ hdirty x (hd ▸ hx)) hA h17 h20 hi) hv hn

/-- **A leaf that writes frame ranges** of `fwRs` to a cut over the frame and the segment. -/
theorem fedge {X : PCtx} (L : LPre X fwRs [56]) {A B : Cut2} {restA : List (Nat × Nat)}
    (hArs : A.rs = PutKit.rs ++ restA) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    (SB : Shape B [] [56]) (hBa : B.aliases = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hPF : P g st.data → PF X fwRs s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none)
    (hok : edgeOk2 σ A B 2 S lim = true) (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fwRs)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hP : PF X fwRs s' Q (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k X.d.m0 8 (Out X.d) NoH B P' (gOf σ (A.envAt k g st.data)) st' :=
  have hg' : Gh X (gOf σ (A.envAt k g st.data)) := (hPF hA.p).1.over L.ex hσ
  frame_leaf L hArs hArsp hA hPF hso hok hcov hlimF hg' hm hpc SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd L hg') hP

/-! ## From the loop's head -/

/-- **From the loop's head on entry**, `nbits > 0` bits from `bb`, the machine `s1`: the loop,
then the next hint. -/
theorem head_run (B : BCtx k c value bits nbits) {s1 : SegMem GPow}
    (hown : s1.seg.own = c.s.seg.own) {bb : Nat} (hbb : bb + nbits ≤ maxCells) (hn0 : 0 < nbits)
    {res : Except Fault (SegMem GPow)}
    (hres : res = .ok (putEachSeg s1 bb (Body.bitF (sl (X c value bits nbits)).1.word) nbits))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH headO (fun g m ↦ PF (X c value bits nbits) fwRs s1
      (fun _ ↦ True) g m ∧ OW (X c value bits nbits) g) g st)
    (h29 : g 29 = BitVec.ofNat 64 nbits) (h49 : g 49 = BitVec.ofNat 64 bb) :
    Eventually (step1 Host.exe) (Done k c res) st :=
  (Body.loop_run B.hp B.hO B.hG B.hSp B.H.toHFrame hown B.hnb hbb hn0
    (head_at B.H.toHFrame hA h29 (by have := B.hnb; omega) h49
      (by unfold maxCells at hbb; omega))).mono
    fun _ h ↦ h.elim (fun h ↦ .inl ⟨h.1, _, hres, h.2⟩) fun h ↦ .inr (.inr h)

/-- **From the hint read again after `heap_base`** (`reHB`), the heap's base `b`, the machine `s''`
after `heap_base`: the next hint, or the loop. -/
theorem reHB_run (B : BCtx k c value bits nbits) {s'' : SegMem GPow}
    (hown : s''.seg.own = c.s.seg.own) {b : Nat} (hbb : b + nbits ≤ maxCells)
    {res : Except Fault (SegMem GPow)}
    (hres : res = .ok (putEachSeg s'' b (Body.bitF (sl (X c value bits nbits)).1.word) nbits))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH reHB (fun g m ↦ (PF (X c value bits nbits) fwRs s''
      (fun _ ↦ True) g m ∧ OW (X c value bits nbits) g) ∧ g 49 = BitVec.ofNat 64 b) g st) :
    Eventually (step1 Host.exe) (Done k c res) st := by
  have L := lpre B.H B.ht
  obtain ⟨⟨⟨hg, -, -⟩, hw⟩, h49⟩ := hA.p
  have ho := ObsKit.ogh hg
  have hn : nbits < 2 ^ 32 := by have := B.hnb; omega
  have w8 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 nbits :=
    (B.H.fields (8, 4, nbits) (by simp [fsB, fsOf])).1
  have h8 := hint_val B.H.toHandlerPre (B := reHB) rfl rfl hA hg.base hg.sa ho.q w8 (by decide)
  refine hA.walk B.hp wReHB ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- `nbits = 0`: the next hint.
    have hz : zeroC.eval (reHB.envAt k g st.data) = true := hcd.1
    rw [zeroC_eval h8 hn] at hz
    have h0 : nbits = 0 := of_decide_eq_true hz
    have hB := fedge (B := exitNext) L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1.1)
      hown
      (lookup_none (ks := []) rfl (by decide)) ok_RX.1 ok_RX.2 (by decide) hm hpc id
    refine .done _ (.inl ⟨hpc, s'', ?_, next_done B.H.toHFrame hB⟩)
    rw [hres, h0]
    rfl
  · -- The loop.
    have hz : zeroC.eval (reHB.envAt k g st.data) = false := hcd.1
    rw [zeroC_eval h8 hn] at hz
    have hn0 : 0 < nbits := Nat.pos_of_ne_zero (of_decide_eq_false hz)
    have hB := fedge (B := headO) (σ := σHH) (P' := fun g m ↦ PF (X c value bits nbits) fwRs s''
        (fun _ ↦ True) g m ∧ OW (X c value bits nbits) g) L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA
      (fun h ↦ h.1.1) hown (lookup_none (ks := [29, 49]) rfl (by decide)) ok_RH.1 ok_RH.2
      (by decide) hm hpc fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩
    refine head_run B hown hbb hn0 hres hB h8 ?_
    show (Sym.un .trunc .W32 (.var 49)).eval (reHB.envAt k g st.data) = _
    exact trunc_eval h49 (by unfold maxCells at hbb; omega)

/-- **Back from `heap_base`** of the pointer's cell `fp + p`, below `MAX_CELLS`: the error exit
9580 on its fault or the run's past `MAX_CELLS`, else the hint read again. -/
theorem afterHB_run (B : BCtx k c value (.heap p) nbits) (hp : c.fp + p < maxCells)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH afterHB (fun g m ↦
      PHB (X c value (.heap p) nbits) fwRs (so (X c value (.heap p) nbits)) (c.fp + p) g m ∧
        (OW (X c value (.heap p) nbits) g ∧ g 29 = BitVec.ofNat 64 nbits)) g st) :
    Eventually (step1 Host.exe) (Done k c (bitDecomposeM c.fp value (.heap p) nbits c.s)) st := by
  have L := lpre B.H B.ht
  obtain ⟨hPHB, hw, h29⟩ := hA.p
  have hn : nbits < 2 ^ 32 := by have := B.hnb; omega
  unfold PHB at hPHB
  cases hres : heapBaseS (M := SegMem GPow) (c.fp + p) (so (X c value (.heap p) nbits)) with
  | ok q =>
    obtain ⟨b, s''⟩ := q
    rw [hres] at hPHB
    obtain ⟨hPF, h27, h27b, h47⟩ := hPHB
    have hown : s''.seg.own = c.s.seg.own := (heapBase_own hres).trans so_own
    have hrows : s''.seg.rows = c.s.seg.rows := (heapBase_rows hres).trans so_rows
    have hb : b < 2 ^ 32 := by have := (g 27).isLt; rw [← h27b]; omega
    have hA' := PutKit.at2_withP (P' := fun g m ↦ PF (X c value (.heap p) nbits) fwRs s''
      (fun _ ↦ True) g m ∧ OW (X c value (.heap p) nbits) g) hA ⟨hPF, hw⟩
    have hniche : nicheC.eval (afterHB.envAt k g st.data) = false := by
      rw [nicheC_eval h27]; simp
    have hrun := runHC_eval (env := afterHB.envAt k g st.data) h27b h29 hb hn
    refine hA.walk B.hp wAfterHB ⟨rfl, trivial, trivial, trivial⟩
      ⟨fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
    · have h : nicheC.eval (afterHB.envAt k g st.data) = true := hcd.1
      rw [hniche] at h
      cases h
    · -- The run past `MAX_CELLS`: `errH`.
      have h : runHC.eval (afterHB.envAt k g st.data) = true := hcd.1
      rw [hrun] at h
      have hres' := bd_err B.ht (bits_heap_run_err hp hres (of_decide_eq_true h))
      have hB := fedge (B := errH) L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA' (fun h ↦ h.1) hown
        (lookup_none (ks := []) rfl (by decide)) ok_BE.1 (by rw [List.append_nil]; exact ok_BE.2)
        (by decide) hm hpc id
      exact (errH_run B.hp B.hE B.H hown hB).mono fun _ h ↦ h.elim (err80 hres' hrows)
        fun h ↦ .inr (.inr h)
    · -- The hint again.
      have h : runHC.eval (afterHB.envAt k g st.data) = false := hcd.1
      rw [hrun] at h
      have hbb : b + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h)
      have hg := hPF.1
      have ho := ObsKit.ogh hg
      have hB := PutKit.hintF_leaf (B := reHB) (σ := σBR) (j := 50) (n := 24)
        (P' := fun g m ↦ (PF (X c value (.heap p) nbits) fwRs s'' (fun _ ↦ True) g m ∧
          OW (X c value (.heap p) nbits) g) ∧ g 49 = BitVec.ofNat 64 b)
        L B.H.toHandlerPre (restA := []) rfl rfl ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA'
        (fun h ↦ h.1) hown (lookup_none (ks := [49]) rfl (by decide))
        (by rw [Body.gOf_none rfl]; exact ho.q) ok_BR.1 (by rw [List.append_nil]; exact ok_BR.2)
        (by decide) hm hpc fun h ↦ ⟨⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩, ?_⟩
      · exact reHB_run B hown hbb (res_ok B.ht (bits_heap_ok hp hres hbb)) hB
      · show (rg wAfterHB.S2 .rdx).eval (afterHB.envAt k g st.data) = _
        rw [ok_BR_rdx, bytes_eval, show (8 : Nat) * 4 = 32 from rfl]
        show BitVec.ofNat 64 ((g 27).toNat / 2 ^ 32 % 2 ^ 32) = _
        rw [h27b, Nat.mod_eq_of_lt hb]
  | error f =>
    rw [hres] at hPHB
    obtain ⟨s'', hrows0, hown0, hPF, t, ht, ht23⟩ := hPHB
    have hown : s''.seg.own = c.s.seg.own := hown0.trans so_own
    have hrows : s''.seg.rows = c.s.seg.rows := hrows0.trans so_rows
    have hres' := bd_err B.ht (bits_heap_err (nbits := nbits) hp hres)
    have hA' := PutKit.at2_withP (P' := PF (X c value (.heap p) nbits) fwRs s'' (fun _ ↦ True))
      hA hPF
    have hniche : nicheC.eval (afterHB.envAt k g st.data) = true := by
      rw [nicheC_eval ht]; rcases ht23 with rfl | rfl <;> decide
    refine hA.walk B.hp wAfterHB ⟨rfl, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ ?_, trivial⟩
    · -- `heap_base`'s fault: the shared `ExecError::new`, the exit 9580.
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_BErr
      refine (err_leafG (os := [56]) (tag := t) B.hE B.H.toPieceCore (fwRs_in B.H.toHFrame)
        (A := afterHB) (B := afterErr2) (restA := []) rfl rfl rfl hA' hPF hown
        (fun r b n hb hr i hi ↦ by
          rw [regions_rs (k := k) (B := afterHB) (rest := []) rfl,
            List.getElem?_eq_none (by simp; omega)] at hb
          cases hb)
        (ObsKit.ogh hPF.1).prog hm hpc hok hlim (by decide) hcov hrsp hrdi hrcx hrsi htag
        (by
          show (BitVec.ofNat 64 ((g 27).toNat / 2 ^ (8 * 0) % 2 ^ 32)).toNat % 2 ^ 32 = t
          rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, ht,
            toNat_ofNat_lt (by rcases ht23 with rfl | rfl <;> decide)]
          rcases ht23 with rfl | rfl <;> decide)
        (by rcases ht23 with rfl | rfl <;> decide) (by rcases ht23 with rfl | rfl <;> decide) rfl rfl rfl (by decide)).bind fun st2 h2 ↦ ?_
      rcases h2 with h2 | h2
      · exact (err2_tail B.hp B.H.toHFrame h2).mono fun _ h ↦ err80 hres' hrows h
      · exact .done _ (.inr (.inr h2))
    · have h : nicheC.eval (afterHB.envAt k g st.data) = false := hcd.2.1
      rw [hniche] at h
      cases h
    · have h : nicheC.eval (afterHB.envAt k g st.data) = false := hcd.2.1
      rw [hniche] at h
      cases h


/-- **The hint read again after the observe** (`hintR`): the stack's run or `heap_base`, then the
loop, the next hint or the error exit 9580. -/
theorem hintR_run (B : BCtx k c value bits nbits) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH hintR (OD (X c value bits nbits) fwRs) g st) :
    Eventually (step1 Host.exe) (Done k c (bitDecomposeM c.fp value bits nbits c.s)) st := by
  have L := lpre B.H B.ht
  obtain ⟨⟨hg, -, -⟩, hw⟩ := hA.p
  have ho := ObsKit.ogh hg
  have hfp : c.fp < 2 ^ 32 := B.H.locals.fpLt
  have hn : nbits < 2 ^ 32 := by have := B.hnb; omega
  have w8 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 8) 4 nbits :=
    (B.H.fields (8, 4, nbits) (by simp [fsB, fsOf])).1
  have w12 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 12) 4 (tagOf bits) :=
    (B.H.fields (12, 4, tagOf bits) (by simp [fsB, fsOf])).1
  have w16 : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 16) 4 (offOf bits) :=
    (B.H.fields (16, 4, offOf bits) (by simp [fsB, fsOf])).1
  have h8 := hint_val B.H.toHandlerPre (B := hintR) rfl rfl hA hg.base hg.sa ho.q w8 (by decide)
  have h12 := hint_val B.H.toHandlerPre (B := hintR) rfl rfl hA hg.base hg.sa ho.q w12 (by decide)
  have h16 := hint_val B.H.toHandlerPre (B := hintR) rfl rfl hA hg.base hg.sa ho.q w16 (by decide)
  have htg : tagOf bits < 2 ^ 32 :=
    lt_of_lt_of_eq (FrameAddress.wordAt_lt w12) (by show (256 : Nat) ^ 4 = 2 ^ 32; decide)
  have hof : offOf bits < 2 ^ 32 :=
    lt_of_lt_of_eq (FrameAddress.wordAt_lt w16) (by show (256 : Nat) ^ 4 = 2 ^ 32; decide)
  have h55 : (hintR.envAt k g st.data).vars 55 = BitVec.ofNat 64 c.fp := ho.fp
  have htag := tagC_eval (env := hintR.envAt k g st.data) h12 htg
  have hrun := runC_eval h55 h16 h8 (by omega)
  have hzero := zeroC_eval h8 hn
  have hcell := cellC_eval h55 h16 (by omega)
  have stack_of : tagC.eval (hintR.envAt k g st.data) = true → ∃ b, bits = .stack b := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact ⟨b, rfl⟩
    | heap q => exact absurd h (by simp [tagOf])
  have heap_of : tagC.eval (hintR.envAt k g st.data) = false → ∃ q, bits = .heap q := fun h ↦ by
    rw [htag] at h
    cases bits with
    | stack b => exact absurd h (by simp [tagOf])
    | heap q => exact ⟨q, rfl⟩
  have toErrH : ∀ {f : Fault}, bitDecomposeM c.fp value bits nbits c.s = .error f →
      ∀ {S : SState} {st' : MachineState}, edgeOk2 [] hintR errH 2 S [] = true →
      Match (hintR.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + errH.i) →
      Eventually (step1 Host.exe) (Done k c (bitDecomposeM c.fp value bits nbits c.s)) st' :=
    fun {f} hres {S st'} hok hm hpc ↦
      (errH_run B.hp B.hE B.H so_own (fedge (B := errH) L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA
        (fun h ↦ h.1) so_own (lookup_none (ks := []) rfl (by decide)) hok
        (by rw [List.append_nil]; exact ok_HE.2.2) (by decide) hm hpc id)).mono
        fun _ h ↦ h.elim (err80 hres so_rows) fun h ↦ .inr (.inr h)
  refine hA.walk B.hp wHintR ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- A stack run past `MAX_CELLS`: `errH`.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.1
    have h : runC.eval (hintR.envAt k g st.data) = true := hcd.1
    rw [hrun] at h
    simp only [offOf] at h
    exact toErrH (bd_err B.ht (bits_stack_err (of_decide_eq_true h))) ok_HE.1 hm hpc
  · -- `nbits = 0` on the stack: the next hint.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.2.1
    have h : runC.eval (hintR.envAt k g st.data) = false := hcd.2.1
    rw [hrun] at h
    simp only [offOf] at h
    have hz : zeroC.eval (hintR.envAt k g st.data) = true := hcd.1
    rw [hzero] at hz
    have h0 : nbits = 0 := of_decide_eq_true hz
    have hres := res_ok B.ht (bits_stack_ok (Nat.le_of_not_lt (of_decide_eq_false h)))
    have hB := fedge (B := exitNext) L rfl rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_own
      (lookup_none (ks := []) rfl (by decide)) ok_HX.1 ok_HX.2 (by decide) hm hpc id
    refine .done _ (.inl ⟨hpc, _, ?_, next_done B.H.toHFrame hB⟩)
    rw [hres, h0]
    rfl
  · -- The stack's run: the loop.
    obtain ⟨b, rfl⟩ := stack_of hcd.2.2.1
    have h : runC.eval (hintR.envAt k g st.data) = false := hcd.2.1
    rw [hrun] at h
    simp only [offOf] at h
    have hbb : c.fp + b + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h)
    have hz : zeroC.eval (hintR.envAt k g st.data) = false := hcd.1
    rw [hzero] at hz
    have hn0 : 0 < nbits := Nat.pos_of_ne_zero (of_decide_eq_false hz)
    have hB := fedge (B := headO) (σ := σHS) (P' := OD (X c value (.stack b) nbits) fwRs) L rfl
      rfl ⟨rfl, rfl, rfl⟩ rfl hA (fun h ↦ h.1) so_own (lookup_none (ks := [29, 49]) rfl (by decide))
      ok_HH.1 ok_HH.2 (by decide) hm hpc fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩
    refine head_run B so_own hbb hn0 (res_ok B.ht (bits_stack_ok hbb)) hB h8 ?_
    show (Sym.un .trunc .W32 offH).eval (hintR.envAt k g st.data) = _
    refine trunc_eval ?_ (by unfold maxCells at hbb; omega)
    show BinOp.apply .add .W64 ((hintR.envAt k g st.data).vars 55)
      ((hintR.envAt k g st.data).load 2 16 4) = _
    rw [h55, h16, add64]
    rfl
  · -- The heap pointer's cell past `MAX_CELLS`: `errH`.
    obtain ⟨q, rfl⟩ := heap_of hcd.2.1
    have h : cellC.eval (hintR.envAt k g st.data) = true := hcd.1
    rw [hcell] at h
    have hge : maxCells ≤ c.fp + q := by
      simp only [offOf, Bool.not_eq_true'] at h
      exact Nat.le_of_not_lt (of_decide_eq_false h)
    exact toErrH (bd_err B.ht (bits_heap_cell_err hge)) ok_HE.2.1 hm hpc
  · -- `heap_base`.
    obtain ⟨q, rfl⟩ := heap_of hcd.2.1
    have h : cellC.eval (hintR.envAt k g st.data) = false := hcd.1
    rw [hcell] at h
    have hq : c.fp + q < maxCells := by
      simp only [offOf, Bool.not_eq_false'] at h
      exact of_decide_eq_true h
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_HB
    refine (heapBase_leaf (B := afterHB) (cell := c.fp + q) B.hHB L (restA := [(50, 24)]) rfl rfl rfl
      ⟨rfl, rfl, rfl⟩ rfl hA hA.p.1 so_own (fun r b n hb hr i hi ↦ ?_) ⟨104, by decide, by decide⟩
      (lookup_none (ks := [29]) rfl (by decide)) hok hlim hcov hrsp hrdi hrsi hrdx ?_ hm hpc
      (R := fun g' ↦ OW (X c value (.heap q) nbits) g' ∧ g' 29 = BitVec.ofNat 64 nbits)
      fun d2 ↦ ⟨hw.of_eq (ObsKit.gC_hb (by decide) (by decide) rfl)
        (ObsKit.gC_hb (by decide) (by decide) rfl) (ObsKit.gC_hb (by decide) (by decide) rfl),
        h8⟩).bind fun st2 h2 ↦ ?_
    · rw [regions_rs (k := k) (B := hintR) (rest := [(50, 24)]) rfl] at hb
      rcases r with _ | _ | _ | r
      · omega
      · omega
      · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [ho.q]
        exact B.H.hint.mapped i (by simp only [hintBytes]; omega)
      · simp at hb
    · show ((offH.eval (hintR.envAt k g st.data)).setWidth 32).toNat = c.fp + q
      show ((BinOp.apply .add .W64 ((hintR.envAt k g st.data).vars 55)
        ((hintR.envAt k g st.data).load 2 16 4)).setWidth 32).toNat = _
      rw [h55, h16, add64]
      simp only [offOf]
      rw [BitVec.toNat_setWidth, toNat_ofNat_lt (by unfold maxCells at hq; omega)]
      exact Nat.mod_eq_of_lt (by unfold maxCells at hq; omega)
    rcases h2 with h2 | h2
    · exact afterHB_run B hq h2
    · exact .done _ (.inr (.inr h2))

/-- **From the observe done** (`obs`): the hint read again, then the handler's end. -/
theorem obs_run (B : BCtx k c value bits nbits) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH obs (OD (X c value bits nbits) fwRs) g st) :
    Eventually (step1 Host.exe) (Done k c (bitDecomposeM c.fp value bits nbits c.s)) st := by
  have L := lpre B.H B.ht
  obtain ⟨⟨hg, -, -⟩, hw⟩ := hA.p
  refine hA.walk B.hp wObs ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact hintR_run B (PutKit.hintF_leaf (B := hintR) (σ := []) (j := 50) (n := 24)
    (P' := OD (X c value bits nbits) fwRs) L B.H.toHandlerPre (restA := []) rfl rfl
    ⟨rfl, rfl, rfl⟩ (by decide) rfl rfl hA (fun h ↦ h.1) so_own
    (lookup_none (ks := []) rfl (by decide)) (by rw [Body.gOf_none rfl]; exact (ObsKit.ogh hg).q)
    ok_OH.1 (by rw [List.append_nil]; exact ok_OH.2) (by decide) hm hpc
    fun h ↦ ⟨h, hw.over ⟨rfl, rfl, rfl⟩ rfl⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs
