module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Values
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Model
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Err
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: `CellsSpec` proved

From the entry (`entry_at`), the entry's walk to the loop's head at cell `0` (`entry_ge`); each
cell (`loop_step`): in range on to the next cut, past `MAX_CELLS` at the first `at` (4756) or the
second (4771) with the machine as at the entry (`ErrPre`); after the last, at 4950 with
`CellsDone` (`done_post`). From 4756 and 4771 to the error exits 9604 and 9616 (`ExecError::new`'s
call and the `Ok` niche's test): `site1`, `site2` (`Err.lean`).

The cells' page lookups come later (the reads, `ReadsSpec`): this piece has no panic site.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (cellLt cellLt_eval)
open ProverAsm.Model.Execute (keccakOffsets maxCells Fault)
open LeanVM.Semantics (KeccakState KeccakFlags)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {mo : Vector Nat 4} {tail b8 cap out : Nat}
  {x : Vector Nat 2} {flags : KeccakFlags} {la : BitVec 64} {hk : VecHdr}
  {ks : Array KeccakState}

/-! ## The cuts' bytes -/

/-- **A cut over the frame and read-only regions `rest` is within the run's bytes.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Under.cut_ro {z : HCtx} (hp : Under ρ k z) {A : Cut2} {g : Nat → BitVec 64} {rest : List Region}
    (hreg : A.regions g = (z.R - 8#64, frameRegBytes) :: rest) (hro : ∀ (j : Nat) (b : Region), rest[j]? = some b → j + 1 ∈ A.ro ∧ Reads ρ (InRange b.1 b.2))
    (d : DataMem) : A.In (ρ.Rd d) (ρ.Wr d) g := by
  intro r b n hb i hi
  rw [hreg] at hb
  cases r with
  | zero =>
    obtain ⟨rfl, rfl⟩ : z.R - 8#64 = b ∧ frameRegBytes = n := by simpa using hb
    exact (hp.frame d le_rfl i hi).imp_right fun h _ ↦ h
  | succ j =>
    obtain ⟨h1, h2⟩ := hro j (b, n) (by simpa using hb)
    exact ⟨h2 d _ (inRange_at _ hi), fun h ↦ absurd h1 h⟩

/-- `cell_parts`' table is the run's to read. -/
theorem parts_ro (hp : KOn ρ k c la) : Reads ρ (InRange (addrOf WalkMem.cellPartsLabel) 272) := hp.ro (WalkMem.cellPartsLabel, 272) parts_mem

/-- **The loop's cut is within the run's bytes.** -/
theorem loop_in (hp : KOn ρ k c la) {j : Nat} {g : Nat → BitVec 64} {st : MachineState} (hA : AtK k c (loopCut j) g st) (hg : g 17 = c.R - 8#64) :
    (loopCut j).In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  have h18 : g 18 = addrOf WalkMem.cellPartsLabel := hA.m.labels WalkMem.cellPartsLabel 1 (show List.lookup WalkMem.cellPartsLabel labs = some 1 by simp [labs])
  refine hp.cut_ro (rest := [(addrOf WalkMem.cellPartsLabel, 272)]) (by simp [Cut.regions, loopCut, rsL, hg, h18]) (fun i b hb ↦ ?_) _
  match i with
  | 0 =>
    obtain rfl : (addrOf WalkMem.cellPartsLabel, 272) = b := by simpa using hb
    exact ⟨by simp [loopCut], parts_ro hp⟩
  | i + 1 => simp at hb

/-- **The entry's cut is within the run's bytes.** -/
theorem entry_in (hp : KOn ρ k c la) (H : HFrame c.toHCtx) (d : DataMem) : entryCut.In (ρ.Rd d) (ρ.Wr d) (gK c) := by
  refine hp.cut_ro (rest := [(addrOf WalkMem.cellPartsLabel, 272), (c.q, 48)]) (entry_regions (k := k) H (d := c.m0)) (fun i b hb ↦ ?_) _
  match i with
  | 0 =>
    obtain rfl : (addrOf WalkMem.cellPartsLabel, 272) = b := by simpa using hb
    exact ⟨by simp [entryCut], parts_ro hp⟩
  | 1 =>
    obtain rfl : (c.q, 48) = b := by simpa using hb
    exact ⟨by simp [entryCut], hp.op⟩
  | i + 2 => simp at hb

/-! ## A cut's environment -/

/-- Region 0's base at a cut of the piece: `R - 8`. -/
theorem base0 (HF : HFrame c.toHCtx) {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtK k c A g st) (hA0 : A.rs[0]? = some (17, CellsKit.frameBytes + 8)) {d : MachineData} :
    (A.envAt k g d).base 0 = c.R - 8#64 := by
  have : (A.envAt k g d).base 0 = g 17 := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hA0]
    rfl
  rw [this]
  have := hA.fixed.base
  rw [HF.rsp] at this
  rw [← this, BitVec.add_sub_cancel]

/-- A known word of a cut's region 0 at `off + 8`, as the frame's word at `R + off`. -/
theorem frame_word (HF : HFrame c.toHCtx) {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtK k c A g st) (hA0 : A.rs[0]? = some (17, CellsKit.frameBytes + 8)) {off n : Nat}
    {v : Sym} (hw : ⟨0, off + 8, n, v⟩ ∈ A.words) {y : Nat}
    (hy : (v.eval (A.envAt k g st.data)).toNat = y) (hyn : y < 256 ^ n) :
    WordAt st.data.dmem (c.R + BitVec.ofNat 64 off) n y := by
  refine wordAt_of_digits hyn fun i hi ↦ ?_
  have := hA.m.known ⟨0, off + 8, n, v⟩ hw i hi
  have e : (A.envAt k g st.data).base 0 + BitVec.ofNat 64 (off + 8 + i) =
      c.R + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    rw [base0 HF hA hA0, show off + 8 + i = (off + i) + 8 by omega,
      FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc]
  rw [e] at this
  refine this.trans ?_
  rw [Sym.byteOf, hy, Nat.pow_mul]

omit [Host] in
theorem gOfL_ne [Kraken.Labels] {env : Env} {j i : Nat} (h : i ≠ 44 + j) :
    gOf (σL j) env i = env.vars i := by
  unfold gOf sv σL
  simp only [List.lookup, beq_false_of_ne h]
  rfl

omit [Host] in
theorem gOfL_eq [Kraken.Labels] {env : Env} {j : Nat} :
    gOf (σL j) env (44 + j) = (Sym.un .trunc .W32 (cellB j)).eval env := by
  unfold gOf sv σL
  simp [List.lookup]

/-- **A leaf before `ExecError::new`'s arguments** (`errLeafOk`): `ErrPre`. -/
theorem err_leaf (H : Pre c mo tail b8 cap out x flags la hk ks) {A : Cut2} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtK k c A g st)
    (hA0 : A.rs[0]? = some (17, CellsKit.frameBytes + 8)) {offs : List Nat} (hg : GE c offs out g)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hok : errLeafOk S = true) :
    ErrPre c la hk st'.data := by
  have HF := H.toHFrame
  simp only [errLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hsp, hsi⟩, hdx⟩, h15⟩, hW⟩ := hok
  have hrsp : rspOf st'.data = c.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
    rw [base0 HF hA hA0]
    exact BitVec.sub_add_cancel _ _
  refine ⟨mid_of_cw H hrsp (hm.df.trans hA.p.1)
    ((hm.regs .r15 _ h15).trans (hA.fixed.regs .r15)) (hA.kept.trans (hm.kept_ro hA.wf))
    fun p hp ↦ (hm.sameOutside_within hA.wf hW p fun ⟨q, hq, _⟩ ↦ by cases hq).trans
      (hA.p.2 p hp), ?_, ?_⟩
  · exact (hm.regs .rsi _ hsi).trans hg.prog
  · show st'.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ hdx, bytes_of 0 4 (var_of rfl hg.pc) (by have := hg.pcLt; omega)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt hg.pcLt]

/-! ## A cell -/

/-- **Cell `j`'s iteration** (4747, `j < 17`): in range, on to `nextCut j` with cell `j`'s ghost;
`fp + offset` past `MAX_CELLS`, at 4756; `fp + offset + step`, at 4771. -/
theorem loop_step (hp : KOn ρ k c la) (H : Pre c mo tail b8 cap out x flags la hk ks) {j : Nat}
    (hj : j < 17) {offs : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtK k c (loopCut j) g st) (hg : GE c offs out g) (hc : CellsG offs c.fp j g)
    {R : MachineState → Prop}
    (ok : c.fp + offs.getD (cellOp j) 0 < maxCells → cellV offs c.fp j < maxCells →
      ∀ st' g', AtK k c (nextCut j) g' st' → GE c offs out g' → CellsG offs c.fp (j + 1) g' →
        Eventually ρ.tr R st')
    (err1 : maxCells ≤ c.fp + offs.getD (cellOp j) 0 → ∀ st', st'.pc = Host.addrOf (k + 4756) →
      ErrPre c la hk st'.data → Eventually ρ.tr R st')
    (err2 : c.fp + offs.getD (cellOp j) 0 < maxCells → maxCells ≤ cellV offs c.fp j →
      ∀ st', st'.pc = Host.addrOf (k + 4771) → ErrPre c la hk st'.data →
        Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  obtain ⟨S0, S1, S2, hw, hchk⟩ := loop_ok j hj
  simp only [loopChk, Bool.and_eq_true] at hchk
  obtain ⟨⟨h0, e1⟩, e2⟩ := hchk
  have HF := H.toHFrame
  have hA0 : (loopCut j).rs[0]? = some (17, CellsKit.frameBytes + 8) := rfl
  have hB := cellB_eval hg (env := (loopCut j).envAt k g st.data) rfl hj
  have hAv := cellA_eval hg (env := (loopCut j).envAt k g st.data) rfl hj
  have lo := hg.offLt _ (cellOp_lt j hj).1
  have hfp := hg.fpLt
  have hs := (cellOp_lt j hj).2
  have hmc : maxCells = 268435456 := rfl
  have tB := cellLt_eval hB (by unfold cellV; omega)
  have tA := cellLt_eval hAv (by omega)
  refine hp.walk hA (loop_in hp hA hg.base) hw ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- in range: on to the next cut
    obtain ⟨hm, hc', hpc⟩ := hl
    have hcB : (cellLt (cellB j)).eval ((loopCut j).envAt k g st.data) = true := hc'.1
    have hcA : (cellLt (cellA j)).eval ((loopCut j).envAt k g st.data) = true := hc'.2.1
    rw [tB] at hcB
    rw [tA] at hcA
    have lB := of_decide_eq_true hcB
    have lA := of_decide_eq_true hcA
    have hN := AtK.next HF hA hA0 hm hpc h0 (by unfold nextCut; split <;> rfl)
      (by unfold nextCut; split <;> rfl)
    refine ok (by rw [hmc]; exact lA) (by rw [hmc]; exact lB) st1 _ hN
      (hg.mono fun i hi ↦ gOfL_ne (by omega)) fun i hi ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [gOfL_ne (by omega)]
      exact hc i hi
    · refine ⟨?_, by rw [hmc]; exact lB, by rw [hmc]; exact lA⟩
      rw [gOfL_eq, trunc32_of hB, Nat.mod_eq_of_lt (by omega)]
  · -- `fp + offset + step` past `MAX_CELLS`: at 4771
    obtain ⟨hm, hc', hpc⟩ := hl
    have hcB : (cellLt (cellB j)).eval ((loopCut j).envAt k g st.data) = false := hc'.1
    have hcA : (cellLt (cellA j)).eval ((loopCut j).envAt k g st.data) = true := hc'.2.1
    rw [tB] at hcB
    rw [tA] at hcA
    exact err2 (by rw [hmc]; exact of_decide_eq_true hcA)
      (by rw [hmc]; exact Nat.le_of_not_lt (of_decide_eq_false hcB)) st1 hpc
      (err_leaf H hA hA0 hg hm e1)
  · -- `fp + offset` past `MAX_CELLS`: at 4756
    obtain ⟨hm, hc', hpc⟩ := hl
    have hcA : (cellLt (cellA j)).eval ((loopCut j).envAt k g st.data) = false := hc'.1
    rw [tA] at hcA
    exact err1 (by rw [hmc]; exact Nat.le_of_not_lt (of_decide_eq_false hcA)) st1 hpc
      (err_leaf H hA hA0 hg hm e2)

/-! ## After the cells -/

/-- **At 4950**: `CellsDone` with the 17 cells. -/
theorem done_post (H : Pre c mo tail b8 cap out x flags la hk ks) {offs : List Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtK k c doneCut g st)
    (hg : GE c offs out g) (hc : CellsG offs c.fp 17 g) :
    CellsDone c la hk out ((List.range 17).map (cellV offs c.fp)) st.data := by
  have HF := H.toHFrame
  have hA0 : doneCut.rs[0]? = some (17, CellsKit.frameBytes + 8) := rfl
  have hv : ((doneCut.envAt k g st.data)).vars = g := rfl
  have hreg : ∀ (r : Reg64) {j : Nat} {v : Nat}, doneCut.S.reg r = some (.var j) →
      g j = BitVec.ofNat 64 v → v < 2 ^ 64 → (reg st.data r).toNat = v := fun r j v hr hj hl ↦ by
    show (st.data.regs.get64 r).toNat = v
    rw [hA.m.regs r _ hr]
    show (g j).toNat = v
    rw [hj, FrameAddress.toNat_ofNat_lt hl]
  have l4 : opWord c 4 4 < 2 ^ 32 := FrameAddress.wordOfN_lt _ _ 4
  have l1 : opWord c 1 4 < 2 ^ 32 := FrameAddress.wordOfN_lt _ _ 4
  have lout := hg.outLt
  refine ⟨AtK.mid H hA hA0 rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp, fun i hi ↦ ?_⟩
    have hi' : i < 17 := by simpa using hi
    obtain ⟨h1, h2, -⟩ := hc i hi'
    simp only [List.getElem_map, List.getElem_range]
    refine frame_word HF hA hA0 (off := 2240 + 4 * i) (v := .var (44 + i)) ?_ ?_ ?_
    · rw [show 2240 + 4 * i + 8 = 2248 + 4 * i by omega]
      simp only [doneCut, CellsKit.mkCut, List.mem_append, cellWords, List.mem_map,
        List.mem_range]
      exact .inl (.inl (.inr ⟨i, hi', rfl⟩))
    · show (g (44 + i)).toNat = _
      rw [h1, FrameAddress.toNat_ofNat_lt (by have : maxCells = 2 ^ 28 := rfl; omega)]
    · have : maxCells = 2 ^ 28 := rfl
      simp only [Nat.reducePow]; omega
  · exact hreg .r13 rfl hg.r13 (by omega)
  · exact hreg .rbp rfl hg.rbp (by omega)
  · refine frame_word HF hA hA0 (off := 1080) (v := .var 63) (by simp [doneCut, CellsKit.mkCut,
      keptWords]) ?_ (by simp only [Nat.reducePow]; omega)
    show (g 63).toNat = _
    rw [hg.w63, FrameAddress.toNat_ofNat_lt (by omega)]
  · refine frame_word HF hA hA0 (off := 1320) (v := .var 64) (by simp [doneCut, CellsKit.mkCut,
      keptWords]) ?_ (by simp only [Nat.reducePow]; omega)
    show (g 64).toNat = _
    rw [hg.w64, FrameAddress.toNat_ofNat_lt (by omega)]
  · refine frame_word HF hA hA0 (off := 1800) (v := .var 65) (by simp [doneCut, CellsKit.mkCut,
      keptWords]) ?_ ?_
    · show (g 65).toNat = _
      rw [hg.w65, FrameAddress.toNat_ofNat_lt (by omega)]
    · simp only [Nat.reducePow]; omega
  · refine cnts_zero fun i hi ↦ frame_word HF hA hA0 (off := 2112 + 8 * i) (v := .lit 0) ?_ rfl
      (by decide)
    rw [show 2112 + 8 * i + 8 = 2120 + 8 * i by omega]
    simp only [doneCut, CellsKit.mkCut, List.mem_append, zeroWords, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨i, hi, rfl⟩)

/-! ## The cells -/

omit [Host] in
/-- The cells' model: `cellE` of cells `0` to `j - 1` in range (`CellsG`). -/
theorem cells_ok {offs : List Nat} {fp j : Nat} {g : Nat → BitVec 64} (hc : CellsG offs fp j g) :
    ∀ i < j, cellE offs fp i = .ok (cellV offs fp i) := fun i hi ↦
  cellE_ok (hc i hi).2.2 (hc i hi).2.1

/-- **From the loop's head at cell `j`** (`j + n = 16`) to `CellsSpec`'s postcondition, given the
error paths (`ErrSite`). -/
theorem loop_all (hp : KOn ρ k c la) (H : Pre c mo tail b8 cap out x flags la hk ks)
    (E1 : ErrSite ρ k c la hk ks 4756 9604) (E2 : ErrSite ρ k c la hk ks 4771 9616) :
    ∀ n j (g : Nat → BitVec 64) (st : MachineState), j + n = 16 →
      AtK k c (loopCut j) g st → GE c (keccakOffsets mo tail b8 cap out x) out g →
      CellsG (keccakOffsets mo tail b8 cap out x) c.fp j g →
      Eventually ρ.tr
        (fun st ↦
          (st.pc = Host.addrOf (k + 4950) ∧ ∃ cells,
            cellsE c.fp (keccakOffsets mo tail b8 cap out x) = .ok cells ∧
            CellsDone c la hk out cells st.data) ∨
          (∃ f, cellsE c.fp (keccakOffsets mo tail b8 cap out x) = .error f ∧
            ErrAtExit k c la hk ks [9604, 9616] f st) ∨ ρ.Stp st) st := by
  set offs := keccakOffsets mo tail b8 cap out x
  -- The error paths, the model failing at cell `j`.
  have err : ∀ j (g : Nat → BitVec 64), j < 17 → CellsG offs c.fp j g →
      cellE offs c.fp j = .error .outOfMemory → ∀ (i e : Nat), e ∈ [9604, 9616] →
      ErrSite ρ k c la hk ks i e → ∀ st', st'.pc = Host.addrOf (k + i) →
      ErrPre c la hk st'.data →
      Eventually ρ.tr
        (fun st ↦
          (st.pc = Host.addrOf (k + 4950) ∧ ∃ cells, cellsE c.fp offs = .ok cells ∧
            CellsDone c la hk out cells st.data) ∨
          (∃ f, cellsE c.fp offs = .error f ∧ ErrAtExit k c la hk ks [9604, 9616] f st) ∨
          ρ.Stp st) st' := by
    intro j g hj hc he i e hem hE st' hpc hpre
    have hcs : cellsE c.fp offs = .error .outOfMemory := by
      rw [cellsE_eq]
      exact mapM_range_error _ (cellV offs c.fp) j _ (cells_ok hc) he 17 hj
    refine (hE st' hpc hpre).monoR fun st2 h ↦ ?_
    rcases h with ⟨hpc2, hO⟩ | hs
    · exact .inr (.inl ⟨.outOfMemory, hcs, e, hem, hpc2, hO⟩)
    · exact .inr (.inr hs)
  intro n
  induction n with
  | zero =>
    intro j g st hj hA hg hc
    obtain rfl : j = 16 := by omega
    refine loop_step hp H (by decide) hA hg hc (fun _ _ st' g' hN hg' hc' ↦ ?_)
      (fun h1 ↦ err 16 g (by decide) hc (cellE_err1 h1) 4756 9604 (by simp) E1)
      (fun h1 h2 ↦ err 16 g (by decide) hc (cellE_err2 h1 h2) 4771 9616 (by simp) E2)
    refine .done _ (.inl ⟨hN.pc, _, ?_, done_post H hN hg' hc'⟩)
    rw [cellsE_eq]
    exact mapM_range_ok _ _ 17 (cells_ok hc')
  | succ n ih =>
    intro j g st hj hA hg hc
    refine loop_step hp H (by omega) hA hg hc (fun _ _ st' g' hN hg' hc' ↦ ?_)
      (fun h1 ↦ err j g (by omega) hc (cellE_err1 h1) 4756 9604 (by simp) E1)
      (fun h1 h2 ↦ err j g (by omega) hc (cellE_err2 h1 h2) 4771 9616 (by simp) E2)
    have hn : nextCut j = loopCut (j + 1) := by
      unfold nextCut; simp only [show j < 16 by omega, ↓reduceIte]
    rw [hn] at hN
    exact ih (j + 1) g' st' (by omega) hN hg' hc'

/-- **`CellsSpec`**, the code placed at `k`, `ExecError::new`'s contract given. -/
theorem cells_spec (hp : KOn ρ k c la) (hE : ExecErrorNewE ρ c.rt c.S) :
    CellsSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags H
  have hA := entry_at (k := k) H
  refine hp.walk hA (entry_in hp H.toHFrame _) ent_leaves ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hB := AtK.next (B := loopCut 0) H.toHFrame hA rfl hm hpc ent_chk rfl rfl
  exact loop_all hp H (site1 hp hE H) (site2 hp hE H) 16 0 _ st1 rfl hB (entry_ge H)
    fun i hi ↦ absurd hi (Nat.not_lt_zero _)

end

#guard_axioms cells_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
