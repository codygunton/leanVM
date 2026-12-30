module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.BumpWalks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put.Head
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Keep
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Pend
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Own
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Entry
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's put: `bump(c)`

After `put(c, w)` (at `exit`, 8064) the placed write's state is `RowKit`'s piece over the frame
(`rc`, `loc_of`: `RC.Loc` from `PAt` and the frame's words `keep_word` keeps), and `bump(c)` is
`RowKit.Bump`'s edges on `Put.Cuts`' cuts:

- `cntK_ok`, `countsK_ok`, `nbK_eval`: the count, `counts` and the pending count's byte as the
  code writes them;
- `bump_at`: the machine after `put` is at the cut `bump`, the loop's ghosts `xL`;
- `to_tag`: `bump(c)` (an own cell through its page, any other through `Segment::over` and the
  pending count) to `tagCut2` (an own cell) or `tagCut`, or a stop entry; the page table's bound
  (`.LBB520_1690`) dead, the own cells in the pages; the loop's ghosts kept (`KeepL`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC PageIdx CellOff rs0 CntOk CountsOk cntS countsS)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (gE gE_gh gE_fixed base_gh regions_gh got_facts
  env_gh loads)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat shr16 page_eval)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt
  toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (trunc32)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The loop's ghosts. -/
def loopKeys : List Nat := [50, 51, 52, 54, 56, 57, 58, 59, 61]

/-- **The loop's ghosts kept** from `g` to `g'`. -/
def KeepL (g g' : Nat → BitVec 64) : Prop := ∀ j ∈ loopKeys, g' j = g j

/-- The bump's entry ghosts besides `RowKit`'s: the cell `t` (`30`), the loop's. -/
def xL (t j n : Nat) (cp pp : BitVec 64) (hv : VecHdr) (i : Nat) : BitVec 64 :=
  if i = 30 then BitVec.ofNat 64 t else ((loopEx j n cp pp hv).lookup i).getD 0

/-- **The piece's context** at `bump`'s entry `d`: `KECCAK`'s writes `fw`. -/
abbrev rc (c : OpCtx) (s : SegMem GPow) (d : MachineData) (σ : RtState) (h : SegHdrs)
    (tb : Option GPowHdr) : RC := ⟨c, fw c, s, d, σ, h, tb⟩

/-- **The loop's frame words at a bump**: the frees', the words' capacity and pointer, the word
`j`'s address (`24`), the words left in bytes (`64`). -/
structure BumpW (c : OpCtx) (cc : Fin 8) (cp pp : BitVec 64) (hv : VecHdr) (j : Nat)
    (d : DataMem) : Prop where
  hdrs : Hdrs c cc cp pp d
  capW : WordAt d (c.R + 512#64) 8 hv.cap.toNat
  ptrW : WordAt d (c.R + 160#64) 8 hv.ptr.toNat
  addrW : WordAt d (c.R + 24#64) 8 (hv.ptr + BitVec.ofNat 64 (16 * j)).toNat
  leftW : WordAt d (c.R + 64#64) 8 (16 * (placedCells cc - j))

end

public section

/-! ## The code's values -/

theorem cntK_eq [Kraken.Labels] (env : Env) : cntK.eval env = cntS.eval env := by
  apply BitVec.eq_of_toNat_eq
  simp only [cntK, cntS, Sym.eval, UnOp.apply, BinOp.apply, ext, low, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide))]
  omega

theorem cntK_ok [Kraken.Labels] : CntOk cntK := fun env _ hx h1 ↦
  (cntK_eq env).trans (RowKit.cntS_eval hx h1)

theorem countsK_eq [Kraken.Labels] (env : Env) :
    countsK.eval env = (Sym.un .trunc .W32 countsS).eval env := by
  simp only [countsK, countsS, Sym.eval, SBool.eval, cntK_eq]
  rfl

theorem countsK_ok [Kraken.Labels] : CountsOk countsK := fun env _ _ hx hc h1 hcl ↦
  (countsK_eq env).trans (RowKit.countsS_eval hx hc h1 hcl)

theorem nbK_eval [Kraken.Labels] {env : Env} {b : Nat} (h37 : env.vars 37 = BitVec.ofNat 64 b)
    (hb : b < 2 ^ 8) : nbK.eval env = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [nbK, nbS, Sym.eval, h37, UnOp.apply, ext, low, Width.bits, Sym.bytesOf,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one, Nat.mul_zero,
    Nat.mul_one]
  omega

theorem pageIdx_ok [Kraken.Labels] : PageIdx pageIdx := fun env c hc h30 ↦ by
  simp only [pageIdx, Sym.eval, h30, trunc32 hc]
  exact shr16 hc

theorem cellOff_ok [Kraken.Labels] : CellOff cellOffS := fun env c h30 ↦ by
  have e : (Sym.un (.zext .W16) .W32 (.var 30)).eval env = BitVec.ofNat 64 (c % 65536) := by
    simp only [Sym.eval, h30]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [cellOffS, Sym.eval, e]
  apply BitVec.eq_of_toNat_eq
  have hm : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  simp only [Sym.eval, BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    cellBytes, pageCells]
  norm_num
  omega

/-- The page test, the cell's `u32` shifted. -/
theorem page_test [Kraken.Labels] {env : Env} {hc : SegHdrs} {sc : SegMem GPow} {pgt : BitVec 64}
    {n c : Nat} (L : SegLoads env hc sc pgt n) (h30 : env.vars 30 = BitVec.ofNat 64 c)
    (hac : c < 2 ^ 32) :
    (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 30)) (.lit 16))
      (.load 1 80 8))).eval env = !decide (c / pageCells < n) := by
  have hv : (Sym.un .trunc .W32 (.var 30)).eval env = BitVec.ofNat 64 c := by
    simp only [Sym.eval, h30, trunc32 hac]
  have hp := page_eval (e := .un .trunc .W32 (.var 30)) hv L.pages hac L.lt.2.2.2.2.1
  simp only [SBool.eval] at hp ⊢
  rw [hp]

theorem own_iff {T : Type} (s : SegMem T) (c : Nat) :
    s.own c = true ↔ (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2) ∨
      (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2) := by
  simp [SegMem.own, ProverAsm.Model.Segments.inRange, Nat.ble_eq, Nat.blt_eq]

/-! ## Ghosts kept along the edges -/

theorem keepL_refl (g : Nat → BitVec 64) : KeepL g g := fun _ _ ↦ rfl

theorem KeepL.trans {g g' g'' : Nat → BitVec 64} (h : KeepL g g') (h' : KeepL g' g'') :
    KeepL g g'' := fun j hj ↦ (h' j hj).trans (h j hj)

theorem keepL_gOf [Host] [Kraken.Labels] (σ : List (Nat × Sym))
    (hσ : loopKeys.all (fun j ↦ σ.lookup j == none) = true) {A : Cut2} {k : Nat}
    {g : Nat → BitVec 64} {d : MachineData} : KeepL g (gOf σ (A.envAt k g d)) := fun j hj ↦ by
  have h := List.all_eq_true.1 hσ j hj
  simp only [beq_iff_eq] at h
  simp only [gOf, sv, h, Option.getD_none]
  rfl

theorem keepL_gC [Host] [Kraken.Labels] (σ : List (Nat × Sym)) (res : List (Reg64 × Nat))
    (hσ : loopKeys.all (fun j ↦ σ.lookup j == none && res.find? (fun q ↦ q.2 == j) == none) =
      true) {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d d' : MachineData} :
    KeepL g (gC σ res [] (A.envAt k g d) d') := fun j hj ↦ by
  have h := List.all_eq_true.1 hσ j hj
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h2' : res.find? (fun q ↦ q.2 == j) = none := by
    revert h2; cases res.find? (fun q ↦ q.2 == j) <;> simp
  simp only [gC, h2', h1, List.find?_nil, sv, Option.getD_none]
  rfl

/-! ## The piece's context from the placed write's state -/

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {d : MachineData}

/-- **The placed write's state is `RowKit`'s piece's own precondition** at its machine. -/
theorem loc_of (H : OpPre c) (Fr : Frame c la) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T d) :
    (rc c s d σ1 h1 tb1).Loc where
  mid := M.toOpEnd
  rows := M.rows
  on := M.on
  fr := M.frame
  lk := M.lookups
  off := M.rowsOff
  own := M.own
  ownPaged := M.ownPaged
  align := M.align
  segW := M.segW
  pendW := Row.keep_word H M.toOpEnd (by decide) (by decide) Fr.pendW
  fixW := Row.keep_word H M.toOpEnd (by decide) (by decide) Fr.fixW
  pcW := Row.keep_word H M.toOpEnd (by decide) (by decide) H.opLocals.pc32

variable {r : RC}

/-- **The machine after `put` is at the cut `bump`**: its registers R13 `4 j`, RBP `4 n`, R12 the
cell; the loop's words. -/
theorem bump_at (P : r.Loc) {t j n : Nat} {cc : Fin 8} {cp pp : BitVec 64} {hv : VecHdr}
    (hn : n = placedCells cc) (hj : j < n)
    (W : BumpW r.c cc cp pp hv j r.m.dmem)
    (r13 : reg r.m .r13 = BitVec.ofNat 64 (4 * j))
    (rbp : reg r.m .rbp = BitVec.ofNat 64 (4 * n)) (r12 : reg r.m .r12 = BitVec.ofNat 64 t) :
    r.At k bump (r.qE t) (r.gE (xL t j n cp pp hv)) ⟨r.m, Host.addrOf (k + 8064)⟩ := by
  have hn23 := placedCells_le cc
  set x := xL t j n cp pp hv with hx
  have hg := gE_gh P x
  obtain ⟨b0, b1, -⟩ := base_gh (k := k) (B := bump) (more := []) rfl hg (d := r.m)
  have e50 : r.gE x 50 = BitVec.ofNat 64 j := rfl
  have e51 : r.gE x 51 = BitVec.ofNat 64 (4 * n) := rfl
  have e52 : r.gE x 52 = cp := rfl
  have e54 : r.gE x 54 = hv.ptr + BitVec.ofNat 64 (16 * j) := rfl
  have e56 : r.gE x 56 = BitVec.ofNat 64 (16 * (n - j)) := rfl
  have e57 : r.gE x 57 = hv.ptr := rfl
  have e58 : r.gE x 58 = hv.cap := rfl
  have e59 : r.gE x 59 = pp := rfl
  have e61 : r.gE x 61 = BitVec.ofNat 64 n := rfl
  subst hn
  refine RC.entry_at P (D := bDirty) (i := 8064) (ret := 8106) x (fun p hp ↦ ?_)
    (fun w hw i hi ↦ ?_) ⟨rfl, ⟨r.σ, r.h, r.tb, P.seg, trivial⟩⟩
  · simp only [loopRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show reg r.m .r13 = r13S.eval (bump.envAt k (r.gE x) r.m)
      rw [r13_eval (show (bump.envAt k (r.gE x) r.m).vars 50 = BitVec.ofNat 64 j from e50), r13]
    · show reg r.m .rbp = r.gE x 51
      rw [e51, rbp]
    · show reg r.m .r12 = r.gE x 30
      rw [r12]; rfl
  · change r.m.dmem.get? ((bump.envAt k (r.gE x) r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (bump.envAt k (r.gE x) r.m)) i)
    simp only [bWords, keepWords, iterWords, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;>
      rw [b0]
    · exact known_of_wordAt (FrameAddress.frameW W.hdrs.cellsCap) rfl i hi
    · exact known_of_wordAt (FrameAddress.frameW W.hdrs.priorP)
        (by show (r.gE x 59).toNat = _; rw [e59]) i hi
    · exact known_of_wordAt (FrameAddress.frameW W.ptrW)
        (by show (r.gE x 57).toNat = _; rw [e57]) i hi
    · exact known_of_wordAt (FrameAddress.frameW W.hdrs.priorCap)
        (by show (r.gE x 61).toNat = _; rw [e61]; exact toNat_ofNat_lt (by omega)) i hi
    · exact known_of_wordAt (FrameAddress.frameW W.capW)
        (by show (r.gE x 58).toNat = _; rw [e58]) i hi
    · exact known_of_wordAt (FrameAddress.frameW W.addrW)
        (by show (r.gE x 54).toNat = _; rw [e54]) i hi
    · exact known_of_wordAt (FrameAddress.frameW W.leftW)
        (by show (r.gE x 56).toNat = _; rw [e56]; exact toNat_ofNat_lt (by omega)) i hi
    · exact known_of_wordAt (FrameAddress.frameW W.hdrs.cellsP)
        (by show (r.gE x 52).toNat = _; rw [e52]) i hi

/-! ## `bump(c)` -/

/-- The goal of `bump`'s run: a tag cut (`tagCut`, or `tagCut2` for an own cell) with the loop's
ghosts `x`, or a stop entry. -/
abbrev TagGoal (ρ : RunCfg) (k : Nat) (r : RC) (ac : Nat) (x : Nat → BitVec 64) (st : MachineState) : Prop :=
  (∃ g', r.At k tagCut (r.qTag ac) g' st ∧ KeepL (r.gE x) g') ∨
    (∃ g', r.At k tagCut2 (r.qTag ac) g' st ∧ KeepL (r.gE x) g') ∨ ρ.Stp st

/-- **From the overlay cell to `tagCut`**: the overlay cell's count, the pending count pushed. -/
theorem over_tag {ac : Nat} (B : r.BLoc ac) (hp : Under ρ k r.ctx)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {x : Nat → BitVec 64}
    {g : Nat → BitVec 64} (hgx : KeepL (r.gE x) g) {st : MachineState}
    (hA : r.At k overRet (r.qOver ac) g st) :
    Eventually ρ.tr (TagGoal ρ k r ac x) st := by
  obtain ⟨cg, cw, cc, ch, crd, crs⟩ := ok_overGrow
  obtain ⟨mo0, mo1⟩ := mem_over
  obtain ⟨ms1, ms2, ms3, ms4⟩ := mem_pendS
  obtain ⟨ps1, ps2⟩ := ok_pendStore
  obtain ⟨-, -, -, rO, rP, rP2, rS, -⟩ := rsp_bump
  have store : ∀ g1 st1, KeepL (r.gE x) g1 → r.At k pendStore (r.qPendS ac) g1 st1 →
      Eventually ρ.tr (TagGoal ρ k r ac x) st1 := by
    intro g1 st1 hg1 hS
    refine hp.walk hS (hS.cut_pendS hp.ok hp.hin) wPs ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (.inl ⟨_, RowKit.RC.pend_tag_b B rS hS hm hpc ok_pendTag ms1 ms2
      (fun _ h hb ↦ nbK_eval h hb) ms3 (by
        show Sym.low .W32 (g1 30) = _
        obtain ⟨-, -, h30, -⟩ := hS.p
        rw [h30]; exact low32_ofNat ac) ms4,
      hg1.trans (keepL_gOf [(40, .bin .add .W64 (.var 36) (.lit 1))] (by decide))⟩)
  refine hp.walk hA (hA.cut_over hp.ok hp.hin) wO ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    have hP := RowKit.RC.over_pend B rO hA hm hc hpc ok_overPend mo0 (by decide) (hvc := cntK_ok)
    refine hp.walk hP (hP.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wPd ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact store _ _
      ((hgx.trans (keepL_gOf RowKit.σPend (by decide))).trans
        (keepL_gOf RowKit.σPendS (by decide)))
      (RowKit.RC.pend_store B rP hP hm hpc ps1)
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (RowKit.RC.over_grow hp.full hp.hin B hG rO hA hm hc hpc cg cw cc ch crd crs mo1 (by decide)
      (hvc := cntK_ok)).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine hp.walk h2 (h2.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wPd2 ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm, -, hpc⟩ := hl
      exact store _ _
        ((hgx.trans (keepL_gC RowKit.σPend [] (by decide))).trans
          (keepL_gOf RowKit.σPendS (by decide)))
        (RowKit.RC.pend_store B rP2 h2 hm hpc ps2)
    · exact .done _ (.inr (.inr h2))

/-- **From an own cell's page to `tagCut2`.** -/
theorem page_tag {ac : Nat} (B : r.BLoc ac) (hp : Under ρ k r.ctx) {x : Nat → BitVec 64}
    {g : Nat → BitVec 64} (hgx : KeepL (r.gE x) g) {st : MachineState}
    (hA : r.At k pageCut (r.qPage ac) g st) :
    Eventually ρ.tr (TagGoal ρ k r ac x) st := by
  obtain ⟨-, rP, rC, -⟩ := rsp_bump
  obtain ⟨mc1, mc2, mc3⟩ := mem_cell
  refine hp.walk hA (hA.cut_page hp.ok hp.hin) wPg ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hC := RowKit.RC.page_cell B cellOff_ok rP hA hm hpc ok_pageCell
  refine hp.walk hC (hC.cut_cell hp.ok hp.hin) wCe ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact .done _ (.inr (.inl ⟨_, RowKit.RC.cell_tag B rC hC hm hpc ok_cellTag mc1 mc2 mc3
    (by decide) cntK_ok countsK_ok,
    (hgx.trans (keepL_gOf (RowKit.σCellOf cellOffS) (by decide))).trans
      (keepL_gOf RowKit.σCnt (by decide))⟩))

/-- **`bump(c)`**: from the cut `bump` to a tag cut, or a stop entry; the page table's bound is
dead, the cell's page in the table when it is own (`hpaged`). -/
theorem to_tag {ac : Nat} (B : r.BLoc ac) (hp : Under ρ k r.ctx) (hO : OverE ρ r.c.rt r.c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S)
    (hpaged : r.s.own ac = true → ac / pageCells < r.c.n) {x : Nat → BitVec 64}
    (hA : r.At k bump (r.qE ac) (r.gE x) ⟨r.m, Host.addrOf (k + 8064)⟩) :
    Eventually ρ.tr (TagGoal ρ k r ac x) ⟨r.m, Host.addrOf (k + 8064)⟩ := by
  have P := B.pre
  obtain ⟨hg, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  set E := bump.envAt k (r.gE x) r.m with hE
  have L : SegLoads E hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have hacl := B.c_lt
  have h30 : E.vars 30 = BitVec.ofNat 64 ac := hA.p.2.2.1
  obtain ⟨o1, o2, o3, o4, -⟩ := RowKit.own_evals L h30 hacl
  have o5 := page_test L h30 hacl
  obtain ⟨ov0, ov1⟩ := ok_entryOver
  obtain ⟨u0, u1, u2⟩ := used_entry
  obtain ⟨rE, -⟩ := rsp_bump
  have h30x : NativeRustcX64.Sym.low .W32 ((Sym.un .trunc .W32 (.var 30)).eval E) =
      BitVec.ofNat 32 ac := by
    simp only [Sym.eval, h30, trunc32 hacl]
    exact low32_ofNat ac
  have over : ∀ {S}, overLeafOk S = true → UsedW S → ∀ st1, Match E S st1.data →
      Stop.Ok E k st1 (.call overLabel 8106) → r.s.own ac = false →
      Eventually ρ.tr (TagGoal ρ k r ac x) st1 := by
    intro S hok hu st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    have hcall' : callOk2 [] [(.rax, 23)] [] bump
        (RowKit.overOf bDirty 8106 (loopRegs ++ [(.rax, .ptr 3 0), (.r12, .var 30)]) bWords 8117)
        3 S [(0, 0, 8), (1, 248, 256)] [(1, 0, 272)] [] = true := hcall
    have hcov' : (RowKit.low (bump.dirty ++ [(0, 0, 8), (1, 248, 256)] ++ [(1, 0, 272)])).all
        (covered [] (exOf [(.rax, 23)] []) bump
          (RowKit.overOf bDirty 8106 (loopRegs ++ [(.rax, .ptr 3 0), (.r12, .var 30)]) bWords
            8117)) = true := hcov
    refine (RowKit.RC.entry_over_of hp.full hp.hin B hO (A := bump) (D := bDirty) (io := 8106)
      (regs := loopRegs ++ [(.rax, .ptr 3 0), (.r12, .var 30)]) (ws := bWords) (ret := 8117)
      (S := S) (st1 := st1) (x := .un .trunc .W32 (.var 30)) ?hrs ?hrsp hA ?hm ?hpc ?hcall
      ?hwl ?hcov ?hhb ?hrsp1 ?hrdi ?hrsi ?hx ?hw ?hown).bindR
      fun st2 h2 ↦ ?_
    case hrs => exact rfl
    case hrsp => exact rE
    case hm => exact hm
    case hpc => exact hpc
    case hcall => exact hcall'
    case hwl => exact hwl
    case hcov => exact hcov'
    case hhb => exact hhb
    case hrsp1 => exact hrsp1
    case hrdi => exact hrdi
    case hrsi => exact hrsi
    case hx => exact h30x
    case hw => exact hu
    case hown => exact hown
    rcases h2 with h2 | h2
    · exact over_tag B hp hG (keepL_gC [] [(.rax, 23)] (by decide)) h2
    · exact .done _ (.inr (.inr h2))
  have page : ∀ st1, Match E wB.S2 st1.data → st1.pc = Host.addrOf (k + pageCut.i) →
      r.s.own ac = true → ac / pageCells < r.c.n →
      Eventually ρ.tr (TagGoal ρ k r ac x) st1 :=
    fun st1 hm hpc hown hpg ↦ page_tag B hp (keepL_gOf (RowKit.σPageOf pageIdx) (by decide))
      (RowKit.RC.entry_page B pageIdx_ok (A := bump) rfl rE hA hm hpc ok_entryPage u2 hown hpg)
  have dead : r.s.own ac = true → ¬ ac / pageCells < r.c.n → False := fun h1 h2 ↦ h2 (hpaged h1)
  refine hp.walk hA (hA.cut0 hp.ok hp.hin rfl RowKit.ro2_mkCut) wB
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk E _ at hc <;>
    simp only [CondsOk, AllOf, o1, o2, o3, o4, o5, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact (dead ((own_iff _ _).2 (by omega)) (by omega)).elim
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact (dead ((own_iff _ _).2 (by omega)) (by omega)).elim
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact (dead ((own_iff _ _).2 (by omega)) (by omega)).elim
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Put
