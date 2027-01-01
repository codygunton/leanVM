module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Mid
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Exit
public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: the cuts' frame

The piece's cuts run as `At2` over the handler's entry `c.m0` (`AtK`): `fsz = 8`, no outer
memory, the facts `PK` (the direction flag clear, memory changed only in `cw` since the entry).

- `gK c`: the entry's ghosts, `CellsKit.gE`'s with the table's (18) and the op's (19) bases;
- `entry_at`: the entry is at `entryCut`: the frame, the table (`Consts`) and the op's 48 bytes
  (`Pre.opMem`) its regions, the loop's locals, the word at `48(%rsp)` and `cell_parts`' words
  known;
- `AtK.next`: a leaf to a cut whose region 0 is the frame (`edgeChk`), `PK` carried;
- `AtK.mid`: at such a cut, `Mid` (`mid_of_cw`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (CW hiOf)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (NoH known_of_wordAt toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.WalkMem (cellPartsLabel KeccakConsts keccakRoLabels lanesBytes)
open ProverAsm.Model.Execute (keccakCells)
open LeanVM.Semantics (KeccakState KeccakFlags)

@[expose] public section

/-- No outer memory. -/
def NoOut : BitVec 64 → Prop := fun _ ↦ False

/-- **The piece's facts**: the direction flag clear, memory changed only in `cw` since the entry. -/
def PK (c : OpCtx) (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∀ p, ¬ CW c.toHCtx cw p → d.dmem.get? p = c.m0.dmem.get? p

/-- **At a cut of the piece**, entered at `c.m0`. -/
abbrev AtK [Host] (k : Nat) (c : OpCtx) (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  At2 k c.m0 8 NoOut NoH A (PK c) g st

/-- **The entry's ghosts**: `CellsKit.gE`'s (the fixed ones, `fp`, the program, the pc, the word
at `48(%rsp)`), the table's base (18) and the op's (19). -/
def gK [Kraken.Labels] (c : OpCtx) (j : Nat) : BitVec 64 :=
  if j = 18 then addrOf cellPartsLabel else if j = 19 then c.q
  else CellsKit.gE c.toHCtx (hiOf c) j

end

public section

variable [Host] {k : Nat} {c : OpCtx} {mo : Vector Nat 4} {tail b8 cap out : Nat}
  {x : Vector Nat 2} {flags : KeccakFlags} {la : BitVec 64} {hk : VecHdr}
  {ks : Array KeccakState}

/-- The table's 272 bytes are data memory (`KeccakConsts`' words). -/
theorem parts_mapped (hK : KeccakConsts c.m0.dmem) :
    Mapped c.m0.dmem (addrOf cellPartsLabel) 272 := by
  intro i hi
  have hj : i / 16 < keccakCells.length := by simp [keccakCells]; omega
  have hw := hK.1 (i / 16) hj
  by_cases ht : i % 16 < 8
  · have := hw.1.1 (i % 16) ht
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (i / 16) + i % 16 = i by omega] at this
  · have := hw.2.1 (i % 16 - 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this

omit [Host] in
/-- Two ranges, the second not wrapping, apart when no byte of the first is in the second. -/
theorem apart_of_not_mem {a b : BitVec 64} {n m : Nat} (h0 : 0 < n) (h1 : 0 < m)
    (hb : NoWrap b m) (h : ∀ i < n, ¬ InRange b m (a + BitVec.ofNat 64 i)) : Apart b m a n := by
  by_contra hna
  obtain ⟨p, ⟨h2, h3⟩, h4, h5⟩ := common_of_not_apart (by omega) (by omega) hna
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := n) h4 h5
  exact h i hi ((ProverX64V3Clmul.Runtime.inRange_iff hb).2 ⟨h2, h3⟩)

omit [Host] in
theorem parts_mem [Kraken.Labels] : ((cellPartsLabel, 272) : Label × Nat) ∈ keccakRoLabels :=
  WalkMem.mem_keccakRo_own (by simp [WalkMem.keccakOwnRoLabels])

omit [Host] in
theorem gK_low [Kraken.Labels] {c : OpCtx} {j : Nat} (hj : j < 18) : gK c j = fixedG c.m0 8 j := by
  simp [gK, CellsKit.gE, hj, show j ≠ 18 by omega, show j ≠ 19 by omega]

/-- The entry's environment's regions: the frame, the table, the op. -/
theorem entry_regions (H : HFrame c.toHCtx) {d : MachineData} :
    (entryCut.envAt k (gK c) d).regions =
      [(c.R - 8#64, CellsKit.frameBytes + 8), (addrOf cellPartsLabel, 272), (c.q, 48)] := by
  have h17 : gK c 17 = c.R - 8#64 := by
    rw [gK_low (by decide)]; simp [fixedG, H.rsp]
  simp only [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, entryCut, rsE, rsL, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, h17]
  rfl

omit [Host] in
/-- The cells' and the steps' indices are small. -/
theorem cellOp_lt : ∀ j < 17, cellOp j < 10 ∧ cellStep j ≤ 3 := by decide

omit [Host] in
theorem cellOp_getElem {j : Nat} (hj : j < keccakCells.length) :
    cellOp j = keccakCells[j].1 ∧ cellStep j = keccakCells[j].2 := by
  simp [cellOp, cellStep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- **The handler's entry is at `entryCut`.** -/
theorem entry_at (H : Pre c mo tail b8 cap out x flags la hk ks) :
    AtK k c entryCut (gK c) ⟨c.m0, Host.addrOf (k + 4689)⟩ := by
  have HF := H.toHFrame
  have hreg := entry_regions (k := k) HF (d := c.m0)
  have hnwF : NoWrap (c.R - 8#64) (CellsKit.frameBytes + 8) := H.frame.noWrap
  have hmapF : Mapped c.m0.dmem (c.R - 8#64) (CellsKit.frameBytes + 8) := H.frame.mapped
  obtain ⟨hKc, hro⟩ := H.consts
  have hT := hro _ parts_mem
  have hapT : Apart (c.R - 8#64) (CellsKit.frameBytes + 8) (addrOf cellPartsLabel) 272 :=
    apart_of_not_mem (by decide) (by decide) hnwF fun i hi hin ↦ (hT.2.2 i hi).2.1 (.inr hin)
  have hapO : Apart (c.R - 8#64) (CellsKit.frameBytes + 8) c.q 48 := by
    have := H.opMem.2.2
    unfold Apart at this ⊢
    exact this.symm
  have b0 : (entryCut.envAt k (gK c) c.m0).base 0 = c.R - 8#64 := by rw [Env.base, hreg]; rfl
  have b1 : (entryCut.envAt k (gK c) c.m0).base 1 = addrOf cellPartsLabel := by
    rw [Env.base, hreg]; rfl
  have b2 : (entryCut.envAt k (gK c) c.m0).base 2 = c.q := by rw [Env.base, hreg]; rfl
  have hv : ∀ r : Reg64, c.m0.regs.get64 r = gK c r.idx := fun r ↦ by
    rw [gK_low (by cases r <;> decide)]; exact (fixedG_reg c.m0 8 r).symm
  have g30 : gK c 30 = BitVec.ofNat 64 c.fp := by simp [gK, CellsKit.gE]
  have g31 : gK c 31 = BitVec.ofNat 64 c.prog := by simp [gK, CellsKit.gE]
  have g32 : gK c 32 = BitVec.ofNat 64 c.pc := by simp [gK, CellsKit.gE]
  have g33 : gK c 33 = BitVec.ofNat 64 (hiOf c) := by simp [gK, CellsKit.gE]
  have L := H.locals
  refine ⟨rfl, Fixed.of_low (CellsKit.gE_fixed HF (hiOf c)) fun j hj ↦ ?_, ?_, ?_,
    fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ h ↦ h, fun r hr ↦ by simp [entryCut] at hr,
    H.on.df.df, fun _ _ ↦ rfl⟩
  · simp [gK, CellsKit.gE, hj, show j ≠ 18 by omega, show j ≠ 19 by omega]
  · refine Env.wf_of_ro (by rw [hreg]; exact ⟨⟨hmapF, hnwF⟩, ⟨parts_mapped hKc, hT.1⟩,
      ⟨H.opMem.1, H.opMem.2.1⟩, trivial⟩) ?_
    intro r r' b b' n n' hr hne h1 h2
    rw [hreg] at h1 h2
    have hro' : (entryCut.envAt k (gK c) c.m0).roRegions = [1, 2] := rfl
    rw [hro'] at hr
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact hapT
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        exact hapO
    · simp at hr
    · simp at hr
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ by simp [entryCut] at hp) (fun p hp ↦ by simp [entryCut] at hp)
    · simp only [entryCut, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show rspOf c.m0 = (entryCut.envAt k (gK c) c.m0).base 0 + BitVec.ofInt 64 8
        rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      all_goals exact hv _
    · change c.m0.dmem.get? ((entryCut.envAt k (gK c) c.m0).base w.r +
          BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (entryCut.envAt k (gK c) c.m0)) i)
      simp only [entryCut, List.mem_append, List.mem_singleton] at hw
      rcases hw with (hw | rfl) | hw
      · simp only [CellsKit.frameWords, CellsKit.fpS, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl | rfl <;> dsimp only at hi ⊢ <;> rw [b0]
        · exact known_of_wordAt (FrameAddress.frameW L.fpW)
            (by show (gK c 30).toNat = _; rw [g30]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
        · exact known_of_wordAt (FrameAddress.frameW L.progW)
            (by show (gK c 31).toNat = _; rw [g31]; exact toNat_ofNat_of_wordAt L.progW le_rfl)
            i hi
        · exact known_of_wordAt (FrameAddress.frameW L.pcW)
            (by show (gK c 32).toNat = _; rw [g32]
                exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
      · dsimp only [CellsKit.xWord] at hi ⊢
        rw [b0]
        exact known_of_wordAt (FrameAddress.frameW H.regs.hi)
          (by show (gK c 33).toNat = _; rw [g33]
              exact toNat_ofNat_of_wordAt H.regs.hi le_rfl) i hi
      · simp only [partsWords, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hw
        obtain ⟨j, hj, rfl | rfl⟩ := hw
        all_goals
          have hjl : j < keccakCells.length := by simp [keccakCells]; omega
          obtain ⟨e1, e2⟩ := cellOp_getElem hjl
          obtain ⟨l1, l2⟩ := cellOp_lt j hj
          dsimp only at hi ⊢
          rw [b1]
        · exact known_of_wordAt (hKc.1 j hjl).1
            (by show (BitVec.ofNat 64 (cellOp j)).toNat = _
                rw [FrameAddress.toNat_ofNat_lt (by omega), e1]) i hi
        · exact known_of_wordAt (hKc.1 j hjl).2
            (by show (BitVec.ofNat 64 (cellStep j)).toNat = _
                rw [FrameAddress.toNat_ofNat_lt (by omega), e2]) i hi
    · simp only [entryCut, labs, List.mem_singleton] at hp
      subst hp
      exact b1
    · simp only [entryCut, List.mem_singleton] at hp
      subst hp
      show BinOp.apply .add .W64 (gK c 0) (gK c 2) =
        (entryCut.envAt k (gK c) c.m0).base 2 + BitVec.ofInt 64 0
      rw [b2, show gK c 0 = reg c.m0 .rax from (hv .rax).symm,
        show gK c 2 = reg c.m0 .rcx from (hv .rcx).symm]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact H.regs.q.trans (BitVec.add_zero _).symm

/-- **A leaf to a cut of the piece** whose region 0 is the frame: the leaf's check (`edgeChk`),
`PK` carried. -/
theorem AtK.next (HF : HFrame c.toHCtx) {A B : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtK k c A g st) (hA0 : A.rs[0]? = some (17, CellsKit.frameBytes + 8)) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hchk : edgeChk σ A B S lim = true)
    (hal : B.aliases = []) (hbd : B.bounds = []) :
    AtK k c B (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeChk, Bool.and_eq_true] at hchk
  obtain ⟨⟨hok, hcov⟩, hlim⟩ := hchk
  have hb17 : g 17 = c.R - 8#64 := by
    have := hA.fixed.base
    rw [HF.rsp] at this
    rw [← this, BitVec.add_sub_cancel]
  have hreg : (A.envAt k g st.data).regions[0]? = some (c.R - 8#64, CellsKit.frameBytes + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hA0]
    simp [hb17]
  refine At2.next hA hm hpc hok (fresh2_none le_rfl) (fun q hq ↦ by rw [hal] at hq; cases hq)
    (fun q hq ↦ by rw [hbd] at hq; cases hq)
    (fun a ha ↦ .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov
      (ha.elim id False.elim))) ⟨hm.df.trans hA.p.1, fun p hp ↦ ?_⟩
  refine (hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok) p fun hq ↦ hp ?_).trans
    (hA.p.2 p hp)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hq
  have hq' := List.all_eq_true.mp hlim q hq
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hq'
  obtain ⟨hq0, w, hw, hw1, hw2⟩ := hq'
  rw [hq0, hreg] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have ⟨h0, hn⟩ := CellsKit.cw_mem cw_ok hw
  rw [CellsKit.base_toNat HF] at h1 h2
  have := (frame_iff HF h0 (by unfold CellsKit.frameBytes at hn; omega) (p := p)).2
  have h8 := CellsKit.r_ge HF
  exact ⟨w, hw, this ⟨by omega, by omega⟩⟩

/-- **`Mid` at a cut of the piece**: RSP `R` and R15 the entry's there. -/
theorem AtK.mid (H : Pre c mo tail b8 cap out x flags la hk ks) {A : Cut2} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtK k c A g st) (hA0 : A.rs[0]? = some (17, CellsKit.frameBytes + 8))
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) (hr15 : A.S.reg .r15 = some (.var 15)) :
    Mid c la hk c.s st.data := by
  have HF := H.toHFrame
  have hb17 : g 17 = c.R - 8#64 := by
    have := hA.fixed.base
    rw [HF.rsp] at this
    rw [← this, BitVec.add_sub_cancel]
  refine mid_of_cw H ?_ hA.p.1 ((hA.m.regs .r15 _ hr15).trans (hA.fixed.regs .r15)) hA.kept hA.p.2
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
  have : (A.envAt k g st.data).base 0 = g 17 := by
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get, hA0]
    rfl
  rw [this, hb17]
  exact BitVec.sub_add_cancel _ _

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
