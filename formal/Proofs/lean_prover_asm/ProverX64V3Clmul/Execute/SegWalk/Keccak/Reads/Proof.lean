module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Iter

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: the loop

From the cells' end `CellsDone` (4950): the flags' spills and the first read's `E` (`en_loop`);
each read (`iter_tail`, `x_next`) to the next, by induction on the reads left (`loop_goal`); after
the last, at 5683 (`D`), `ReadsDone` (`d_done`); a read's top limb not zero, from 9628 (`W`), the
`KeccakInput` exit (`w_exit`, given `ReadErr`: `ExecError::new` to 9637, `Reads/Err.lean`).
`reads_spec_of`: `ReadsSpec` given `ReadErr`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 baseWords)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.RC (gOf_keep)
open ProverX64V3Clmul.Execute.SegWalk.Deref.Read (copyM read_snd)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump (sB)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt
  wordOfN_lt)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (readCountsN)
open ProverAsm.Model.Execute (maxCells cellBumps keccakReadsS keccakOffsets Fault)
open ProverAsm.Model.Hints (GPow)
open LeanVM LeanVM.Semantics

@[expose] public section

/-- **`KeccakInput`'s exit from 9628** (`.LBB520_903`, a read's top limb not zero):
`ExecError::new` of the fault, on to the error exit 9637. Proved by `Reads/Err.lean`. -/
def ReadErr [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState) :
    Prop :=
  ∀ mo tail b8 cap out x flags (s : SegMem GPow) (m : MachineData),
    Pre c mo tail b8 cap out x flags la hk ks → Mid c la hk s m → Room ρ s 1 1 →
    Eventually ρ.tr
      (fun ms ↦ ErrAtExit k c la hk ks [9637] .keccakInput ms ∨ ρ.Stp ms)
      ⟨m, Host.addrOf (k + 9628)⟩

/-- `ReadsSpec`'s end. -/
abbrev RGoal [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr) (ks : Array KeccakState)
    (out : Nat) (cells : List Nat) (ms : MachineState) : Prop :=
  (ms.pc = Host.addrOf (k + 5683) ∧ ∃ reads s,
    keccakReadsS cells c.s = .ok (reads, s) ∧
    ReadsDone c la hk out reads (readCountsN cells (segCnt c.s)) s ms.data) ∨
  (∃ f, keccakReadsS cells c.s = .error f ∧ ErrAtExit k c la hk ks [9637] f ms) ∨ ρ.Stp ms

/-- The first-read entry's ghosts: the flags' words in R13 and RBP, `fp`, the flags' shifts,
`out`, the cells, the limbs' words as memory holds them. -/
def xEn (c : OpCtx) (out : Nat) (cells : List Nat) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 50 then reg m .r13 else if j = 51 then reg m .rbp
  else if j = 54 then BitVec.ofNat 64 c.fp
  else if j = 57 then BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 16)
  else if j = 58 then BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 24)
  else if j = 59 then BitVec.ofNat 64 out
  else if 100 ≤ j ∧ j < 117 then BitVec.ofNat 64 (cells.getD (j - 100) 0)
  else if 120 ≤ j ∧ j < 154 then
    BitVec.ofNat 64 (wordOf m.dmem (c.R + BitVec.ofNat 64 (192 + 8 * (j - 120))) 8)
  else 0

end

public section

/-! ## The words -/

theorem mem_limbW {j : Nat} (hj : j < 17) :
    (⟨0, 200 + 16 * j, 8, .var (limbG j)⟩ : Write) ∈ limbW ∧
      (⟨0, 208 + 16 * j, 8, .var (limbG j + 1)⟩ : Write) ∈ limbW :=
  ⟨List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_self⟩,
    List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

theorem keepW_of_limbW {w : Write} (h : w ∈ limbW) : w ∈ keepW :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h))))

theorem keepW_of_flagW {w : Write} (h : w ∈ flagW) : w ∈ keepW :=
  List.mem_append_left _ (List.mem_append_right _ h)

theorem keepW_of_midW {w : Write} (h : w ∈ midW) : w ∈ keepW := List.mem_append_right _ h

theorem mem_cntW {j : Nat} (hj : j < 30) : (⟨0, 2120 + 4 * j, 4, .var (cntG j)⟩ : Write) ∈ cntW :=
  List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

theorem keepW_of_cntW {w : Write} (h : w ∈ cntW) : w ∈ keepW :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h))))

theorem opWord_lt (c : OpCtx) (o : Nat) : opWord c o 4 < 2 ^ 32 :=
  lt_of_lt_of_eq (wordOfN_lt _ _ 4) (by norm_num)

theorem lt_256_8 {n : Nat} (h : n < 2 ^ 64) : n < 256 ^ 8 := lt_of_lt_of_eq h (by norm_num)

theorem lt_256_4 {n : Nat} (h : n < 2 ^ 32) : n < 256 ^ 4 := lt_of_lt_of_eq h (by norm_num)

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {out : Nat} {cells : List Nat}
  {mo : Vector Nat 4} {tail b8 cap : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
  {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-! ## After the last read -/

/-- **`ReadsDone` at `D`** after the last read: `Mid` from the row piece, the limbs, the flags'
words, the counts' room. -/
theorem d_done (P : Pre c mo tail b8 cap out x flags la hk ks) {offs : List Nat}
    (hcells : cellsE c.fp offs = .ok cells) (hroom : CountsFit cellBumps c.s)
    (hnb0 : c.s.seg.nbump = 0) {σ : RtState} {h : SegHdrs} {tb : Option GPowHdr}
    {r : RC} {gD : Nat → BitVec 64} {ms : MachineState}
    (Pr : (rcOf c (st cells c.s 17) ms.data σ h tb).Pre) (hrc : r.c = c)
    (hD : r.At k D (fun _ _ ↦ True) gD ms) (hG : DoneG c out cells c.s gD)
    (htops : ∀ j < 17, (rd cells c.s j).c2 = 0) :
    RGoal ρ k c la hk ks out cells ms := by
  obtain ⟨hl, -, -⟩ := cells_facts hcells
  have hclt : ∀ j < 17, cntR cells c.s j < 2 ^ 32 := fun j hj ↦ by
    have h1 := fit_st hcells hroom (i := j) (by omega) (cells.getD j 0)
    show ((st cells c.s j).slot (cells.getD j 0)).1.count < 2 ^ 32
    omega
  have hw : ∀ {o n : Nat} {j : Nat} {v : Nat}, (⟨0, o + 8, n, .var j⟩ : Write) ∈ keepW →
      (gD j).toNat = v → v < 256 ^ n → WordAt ms.data.dmem (c.R + BitVec.ofNat 64 o) n v :=
    fun hm hv hlt ↦ hrc ▸ RowKit.RC.At.frameWord (more := []) rfl hD (List.mem_append_right _ hm)
      hv hlt
  have hfp : WordAt ms.data.dmem (c.R + 64#64) 8 c.fp :=
    hw (o := 64) (keepW_of_midW (by simp [midW])) hG.g54 (lt_256_8 (hG.g54 ▸ BitVec.isLt _))
  refine .inl ⟨hD.pc, pre cells c.s 17, st cells c.s 17, by
    have := reads_ok cells c.s (by rw [hl]; exact htops)
    rwa [hl] at this, {
      toMid := mid_of_rc P Pr (st_rows _ _ _) (st_ranges _ _ _) hfp
      len := pre_length _ _ _
      cntsLen := (Arith.readCountsN_length _ _).trans hl
      cnts := fun j hj ↦ by
        rw [cnts_getD hl]
        have hv : (if j < 17 then cntR cells c.s j else 0) < 2 ^ 32 := by
          split
          · exact hclt j (by assumption)
          · decide
        refine hw (o := 2112 + 4 * j) (j := cntG j) (keepW_of_cntW ?_) ?_ (lt_256_4 hv)
        · rw [show 2112 + 4 * j + 8 = 2120 + 4 * j by omega]
          exact mem_cntW hj
        · rw [hG.cnts j hj, FrameAddress.toNat_ofNat_lt (by omega)]
      limbs := fun j hj ↦ ?_
      flagsW := ⟨hw (o := 1312) (keepW_of_flagW (by simp [flagW])) hG.g50
          (lt_256_8 (lt_trans (opWord_lt c 1) (by norm_num))),
        hw (o := 1076) (keepW_of_flagW (by simp [flagW])) hG.g52
          (lt_256_4 (lt_of_le_of_lt (Nat.div_le_self _ _) (opWord_lt c 4))),
        hw (o := 1080) (keepW_of_midW (by simp [midW])) hG.g57
          (lt_256_4 (lt_of_le_of_lt (Nat.div_le_self _ _) (opWord_lt c 4))),
        hw (o := 1320) (keepW_of_midW (by simp [midW])) hG.g58
          (lt_256_8 (lt_trans (lt_of_le_of_lt (Nat.div_le_self _ _) (opWord_lt c 4))
            (by norm_num))),
        hw (o := 1800) (keepW_of_midW (by simp [midW])) hG.g59
          (lt_256_8 (hG.g59 ▸ BitVec.isLt _))⟩
      fit := fit_st hcells hroom le_rfl
      nbump := by rw [st_nbump, hnb0]; decide }⟩
  rw [pre_length] at hj
  have hpj : (pre cells c.s 17)[j]'(by rw [pre_length]; exact hj) =
      ((rd cells c.s j).c0, (rd cells c.s j).c1) := by simp [pre]
  rw [hpj]
  have e1 : c.R + 192#64 + BitVec.ofNat 64 (16 * j) = c.R + BitVec.ofNat 64 (192 + 16 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e2 : c.R + 192#64 + BitVec.ofNat 64 (16 * j + 8) =
      c.R + BitVec.ofNat 64 (200 + 16 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  rw [e1, e2]
  have m1 := (mem_limbW hj).1
  have m2 := (mem_limbW hj).2
  rw [show 200 + 16 * j = 192 + 16 * j + 8 by omega] at m1
  rw [show 208 + 16 * j = 200 + 16 * j + 8 by omega] at m2
  exact ⟨hw (keepW_of_limbW m1) (by rw [(hG.limbs j hj).1]; rfl)
      (lt_256_8 (UInt64.toNat_lt _)),
    hw (keepW_of_limbW m2) (by rw [(hG.limbs j hj).2]; rfl) (lt_256_8 (UInt64.toNat_lt _))⟩

/-! ## A read's top limb not zero -/

/-- **From `W`** (9628): `Mid` from the row piece, `KeccakInput`'s exit (`ReadErr`). -/
theorem w_exit (hErr : ReadErr ρ k c la hk ks) (P : Pre c mo tail b8 cap out x flags la hk ks)
    {i : Nat} (hi : i < 17) (hl : cells.length = 17) (hrs : Room ρ (st cells c.s (i + 1)) 1 1) {m' : MachineData} {σ' : RtState}
    {h' : SegHdrs} {tb' : Option GPowHdr}
    (B' : (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').BPre (cells.getD i 0))
    {g gW : Nat → BitVec 64} {ms : MachineState}
    (hW : (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').At k W
      ((rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').qTag (cells.getD i 0))
      gW ms)
    (hK : Kq (rd cells c.s i) g gW) (hne : (rd cells c.s i).c2 ≠ 0)
    (hLG : LoopG c out cells c.s i g) (htops : ∀ j < i, (rd cells c.s j).c2 = 0) :
    Eventually ρ.tr (RGoal ρ k c la hk ks out cells) ms := by
  obtain ⟨-, -, -, σc, hc, tbc, hS, -⟩ := hW.p
  have rW : W.S.reg .rsp = some (.ptr 0 8) := rsp_read.2.2.2.2.2.2.2.2.2.2.2.1
  have r15W : W.S.reg .r15 = some (.var 15) :=
    rsp_read.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have P'' := B'.pre.after rfl rW r15W (fun w hw ↦ List.mem_append_left _ hw) hW
    (fun p hp hin ↦ dirty_fw B'.pre rfl rfl hW.p.1 hp hin) hS (RowKit.sB_rows _ _)
  have heq : sB (copyM (st cells c.s i) (cells.getD i 0)) (cells.getD i 0) =
      st cells c.s (i + 1) := by
    rw [st_succ, read_snd]
    rfl
  have h54 : (gW 54).toNat = c.fp := by rw [hK.2 54 (by decide)]; exact hLG.g54
  have hfp : WordAt ms.data.dmem (c.R + 64#64) 8 c.fp :=
    RowKit.RC.At.frameWord (more := []) rfl hW (o := 64) (v := .var 54)
      (List.mem_append_right _ (List.mem_append_left _ (keepW_of_midW (by simp [midW])))) h54
      (lt_256_8 (h54 ▸ BitVec.isLt _))
  have M := mid_of_rc P (by rw [← heq]; exact P'') (st_rows _ _ _) (st_ranges _ _ _) hfp
  obtain ⟨d, pc⟩ := ms
  have hpc : pc = Host.addrOf (k + W.i) := hW.pc
  subst hpc
  refine (hErr mo tail b8 cap out x flags _ d P M hrs).monoR fun ms h ↦ ?_
  rcases h with h | h
  · exact .inr (.inl ⟨_, reads_error cells c.s (by omega) htops hne, h⟩)
  · exact .inr (.inr h)

/-! ## The loop -/

/-- **From read `i` on**, by induction on the reads left. -/
theorem loop_goal (hp : Under ρ k c.toHCtx) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S)
    (hErr : ReadErr ρ k c la hk ks) (P : Pre c mo tail b8 cap out x flags la hk ks)
    {offs : List Nat} (hcells : cellsE c.fp offs = .ok cells) (hroom : CountsFit cellBumps c.s) (hrm : Room ρ c.s 1 18)
    (hnb0 : c.s.seg.nbump = 0) :
    ∀ n i, i + n = 17 → i < 17 → ∀ m σ h tb g ms, Loop k c out cells i m σ h tb g ms →
      Eventually ρ.tr (RGoal ρ k c la hk ks out cells) ms := by
  obtain ⟨hl, hlt, -⟩ := cells_facts hcells
  have hcl : ∀ j < 17, cells.getD j 0 < 2 ^ 32 := fun j hj ↦ by
    have e : cells.getD j 0 = cells[j]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show j < cells.length by omega]
    rw [e]
    exact lt_trans (hlt _ (List.getElem_mem _)) (by decide)
  have hrs : ∀ i ≤ 17, Room ρ (st cells c.s i) 1 1 := fun i hi ↦
    (hrm.mono le_rfl (by omega : 1 + i ≤ 18)).uses (n := 1) (k := 0) (r := 1) (j := i) (st_uses c.s hlt (by omega))
  intro n
  induction n with
  | zero => intro i hi hi'; omega
  | succ n ih =>
    intro i hin hi m σ h tb g ms L
    refine (iter_tail hp hO hG hcells hroom hrm hnb0 hi L).bindR fun ms2 h2 ↦ ?_
    rcases h2 with ⟨m', σ', h', tb', B', hX | hW | hs⟩ | hs
    · obtain ⟨gX, hX, hK, hz⟩ := hX
      refine (x_next hp hi (hrs i hi.le) B' hX hK hz L.gv L.tops hcl).bindR fun ms3 h3 ↦ ?_
      rcases h3 with ⟨hi16, m3, σ3, h3, tb3, g3, L3⟩ | ⟨hi16, σ3, h3, tb3, gD, Pr, hD, hDG, htops⟩
        | hs
      · exact ih (i + 1) (by omega) (by omega) m3 σ3 h3 tb3 g3 ms3 L3
      · subst hi16
        exact .done _ (d_done P hcells hroom hnb0 Pr rfl hD hDG htops)
      · exact .done _ (.inr (.inr hs))
    · obtain ⟨gW, hW, hK, hne⟩ := hW
      exact w_exit hErr P hi hl (hrs (i + 1) hi) B' hW hK hne L.gv L.tops
    · exact .done _ (.inr (.inr hs))
    · exact .done _ (.inr (.inr hs))


/-! ## The first read's entry -/

omit [Host] in
theorem xEn_limb (c : OpCtx) (out : Nat) (cells : List Nat) (m : MachineData) {t : Nat}
    (ht : t < 34) : xEn c out cells m (120 + t) =
      BitVec.ofNat 64 (wordOf m.dmem (c.R + BitVec.ofNat 64 (192 + 8 * t)) 8) := by
  simp only [xEn, show 120 + t ≠ 50 by omega, show 120 + t ≠ 51 by omega, show 120 + t ≠ 54 by omega,
    show 120 + t ≠ 57 by omega, show 120 + t ≠ 58 by omega, show 120 + t ≠ 59 by omega,
    show ¬ (100 ≤ 120 + t ∧ 120 + t < 117) by omega, show 120 ≤ 120 + t ∧ 120 + t < 154 by omega,
    and_self, ↓reduceIte, Nat.add_sub_cancel_left]

omit [Host] in
theorem xEn_cell (c : OpCtx) (out : Nat) (cells : List Nat) (m : MachineData) {t : Nat}
    (ht : t < 17) : xEn c out cells m (100 + t) = BitVec.ofNat 64 (cells.getD t 0) := by
  simp only [xEn, show 100 + t ≠ 50 by omega, show 100 + t ≠ 51 by omega,
    show 100 + t ≠ 54 by omega, show 100 + t ≠ 57 by omega, show 100 + t ≠ 58 by omega,
    show 100 + t ≠ 59 by omega, show 100 ≤ 100 + t ∧ 100 + t < 117 by omega, and_self,
    ↓reduceIte, Nat.add_sub_cancel_left]

omit [Host] in
theorem xEn_cnt (c : OpCtx) (out : Nat) (cells : List Nat) (m : MachineData) {t : Nat} :
    xEn c out cells m (cntG t) = 0 := by
  simp only [xEn, cntG, show 200 + t ≠ 50 by omega, show 200 + t ≠ 51 by omega,
    show 200 + t ≠ 54 by omega, show 200 + t ≠ 57 by omega, show 200 + t ≠ 58 by omega,
    show 200 + t ≠ 59 by omega, show ¬ (100 ≤ 200 + t ∧ 200 + t < 117) by omega,
    show ¬ (120 ≤ 200 + t ∧ 200 + t < 154) by omega, ↓reduceIte]

omit [Host] in
theorem σEn_lookup {j : Nat} (h30 : j ≠ 30) (h55 : j ≠ 55) (h56 : j ≠ 56) (h52 : j ≠ 52) :
    σEn.lookup j = none := by
  simp only [σEn, List.lookup, beq_false_of_ne h30, beq_false_of_ne h55, beq_false_of_ne h56,
    beq_false_of_ne h52]

/-- **From the cells' end to the first read's `E`**: the flags' spills, the counter, cell `0`;
the row piece entered at the cells' end. -/
theorem en_loop (hp : Under ρ k c.toHCtx) (P : Pre c mo tail b8 cap out x flags la hk ks)
    {offs : List Nat} (hcells : cellsE c.fp offs = .ok cells) {m : MachineData}
    (D : CellsDone c la hk out cells m) :
    Eventually ρ.tr (fun ms ↦ (∃ σ h tb g, Loop k c out cells 0 m σ h tb g ms) ∨
      ρ.Stp ms) ⟨m, Host.addrOf (k + 4950)⟩ := by
  obtain ⟨hl, hlt, -⟩ := cells_facts hcells
  have hcl : ∀ j < 17, cells.getD j 0 < 2 ^ 32 := fun j hj ↦ by
    have e : cells.getD j 0 = cells[j]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show j < cells.length by omega]
    rw [e]
    exact lt_trans (hlt _ (List.getElem_mem _)) (by decide)
  obtain ⟨σ', h', tb', P0⟩ := Mid.rc P D.toMid
  set X0 := xEn c out cells m with hX0
  have hg := RowKit.RC.gE_gh P0.toLoc X0
  have hrsEn : En.rs = rs0 ++ [] := rfl
  obtain ⟨b0, -, -⟩ := RowKit.RC.base_gh (k := k) hrsEn hg (d := m)
  have hgx : ∀ j, 18 ≤ j → j ≠ 20 → j ≠ 27 → j ≠ 33 →
      (rcOf c c.s m σ' h' tb').gE X0 j = X0 j := fun j h1 h2 h3 h4 ↦ gE_keep _ _ h1 h2 h3 h4
  -- a frame word of the entry, as a known word of `En`
  have hknown : ∀ {o n v : Nat} {j : Nat}, WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      (X0 j).toNat = v → ∀ i < n, m.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i)) =
        some (Sym.byteOf (X0 j) i) :=
    fun hw hv i hi ↦ known_of_wordAt (FrameAddress.frameW hw) hv i hi
  have hmapped : ∀ o, o + 8 ≤ 2800 → Mapped m.dmem (c.R + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    have := P0.fr.mapped (o + 8 + i) (by show o + 8 + i < 2808; omega)
    rwa [show (frameReg c.R).1 + BitVec.ofNat 64 (o + 8 + i) =
        c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i by
      show c.R - 8#64 + _ = _
      rw [FrameAddress.sub8_add _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega] at this
  have hEn : (rcOf c c.s m σ' h' tb').At k En (fun _ _ ↦ True)
      ((rcOf c c.s m σ' h' tb').gE X0) ⟨m, Host.addrOf (k + 4950)⟩ := by
    refine RowKit.RC.entry_at P0.toLoc X0 (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show m.regs.get64 .r13 = (rcOf c c.s m σ' h' tb').gE X0 50
        rw [hgx 50 (by decide) (by decide) (by decide) (by decide)]
        simp [hX0, xEn]
      · show m.regs.get64 .rbp = (rcOf c c.s m σ' h' tb').gE X0 51
        rw [hgx 51 (by decide) (by decide) (by decide) (by decide)]
        simp [hX0, xEn]
    · show m.dmem.get? (_ + BitVec.ofNat 64 (w.off + j)) = _
      have hw' : w ∈ cntW ∨ w ∈ limbW ∨ w ∈ cellW ∨ w ∈ midW := by
        simpa only [List.mem_append, or_assoc] using hw
      rcases hw' with hw' | hw' | hw' | hw'
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw'
        rw [List.mem_range] at ht
        show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
          some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 (cntG t)) j)
        rw [b0, hgx _ (by unfold cntG; omega) (by unfold cntG; omega)
          (by unfold cntG; omega) (by unfold cntG; omega)]
        have := hknown (j := cntG t) (D.cnts t ht) (by rw [hX0, xEn_cnt]; rfl) j hj
        rwa [show 2112 + 4 * t + 8 + j = 2120 + 4 * t + j by omega] at this
      · obtain ⟨t, ht, hw'⟩ := List.mem_flatMap.1 hw'
        rw [List.mem_range] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
            some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 (limbG t)) j)
          rw [b0, hgx _ (by unfold limbG; omega) (by unfold limbG; omega)
            (by unfold limbG; omega) (by unfold limbG; omega)]
          have hx := xEn_limb c out cells m (t := 2 * t) (by omega)
          have hw8 : WordAt m.dmem (c.R + BitVec.ofNat 64 (192 + 8 * (2 * t))) 8
              (wordOf m.dmem (c.R + BitVec.ofNat 64 (192 + 8 * (2 * t))) 8) :=
            ⟨hmapped _ (by omega), rfl⟩
          have := hknown (j := limbG t) hw8 (by
            rw [show limbG t = 120 + 2 * t from rfl, hX0, hx]
            exact toNat_ofNat_of_wordAt hw8 le_rfl) j hj
          rwa [show 192 + 8 * (2 * t) + 8 + j = 200 + 16 * t + j by omega] at this
        · show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
            some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 (limbG t + 1)) j)
          rw [b0, hgx _ (by unfold limbG; omega) (by unfold limbG; omega)
            (by unfold limbG; omega) (by unfold limbG; omega)]
          have hx := xEn_limb c out cells m (t := 2 * t + 1) (by omega)
          have hw8 : WordAt m.dmem (c.R + BitVec.ofNat 64 (192 + 8 * (2 * t + 1))) 8
              (wordOf m.dmem (c.R + BitVec.ofNat 64 (192 + 8 * (2 * t + 1))) 8) :=
            ⟨hmapped _ (by omega), rfl⟩
          have := hknown (j := limbG t + 1) hw8 (by
            rw [show limbG t + 1 = 120 + (2 * t + 1) by unfold limbG; omega, hX0, hx]
            exact toNat_ofNat_of_wordAt hw8 le_rfl) j hj
          rwa [show 192 + 8 * (2 * t + 1) + 8 + j = 208 + 16 * t + j by omega] at this
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hw'
        rw [List.mem_range] at ht
        show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
          some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 (cellG t)) j)
        rw [b0, hgx _ (by unfold cellG; omega) (by unfold cellG; omega)
          (by unfold cellG; omega) (by unfold cellG; omega)]
        have hcw := D.cellsW.2 t (by rw [D.cellsW.1]; exact ht)
        have e : cells.getD t 0 = cells[t]'(by rw [D.cellsW.1]; exact ht) := by
          simp [List.getD_eq_getElem?_getD, show t < cells.length by rw [D.cellsW.1]; exact ht]
        have := hknown (j := cellG t) hcw (by
          rw [show cellG t = 100 + t from rfl, hX0, xEn_cell c out cells m ht, e]
          exact toNat_ofNat_of_wordAt hcw (by decide)) j hj
        rwa [show 2240 + 4 * t + 8 + j = 2248 + 4 * t + j by omega] at this
      · simp only [midW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl
        · show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
            some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 54) j)
          rw [b0, hgx 54 (by decide) (by decide) (by decide) (by decide)]
          exact hknown (o := 64) D.fpW (by simp only [hX0, xEn]; exact toNat_ofNat_of_wordAt D.fpW le_rfl) j hj
        · show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
            some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 57) j)
          rw [b0, hgx 57 (by decide) (by decide) (by decide) (by decide)]
          exact hknown (o := 1080) D.w1080 (by simp only [hX0, xEn]; exact toNat_ofNat_of_wordAt D.w1080 (by decide)) j hj
        · show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
            some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 58) j)
          rw [b0, hgx 58 (by decide) (by decide) (by decide) (by decide)]
          exact hknown (o := 1320) D.w1320 (by simp only [hX0, xEn]; exact toNat_ofNat_of_wordAt D.w1320 le_rfl) j hj
        · show m.dmem.get? ((En.envAt k _ m).base 0 + _) =
            some (Sym.byteOf ((rcOf c c.s m σ' h' tb').gE X0 59) j)
          rw [b0, hgx 59 (by decide) (by decide) (by decide) (by decide)]
          exact hknown (o := 1800) D.outW (by simp only [hX0, xEn]; exact toNat_ofNat_of_wordAt D.outW le_rfl) j hj
  have rEn : En.S.reg .rsp = some (.ptr 0 8) := by decide
  have hok0 := ok_En
  simp only [RowKit.EdgeChk, Bool.and_eq_true] at hok0
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok0
  have hU := Under.rc (r := rcOf c c.s m σ' h' tb') hp P0 (.refl _) hp.hin.room
  refine hU.walk hEn (hEn.cut0 hU.ok hU.hin rfl RowKit.ro2_mkCut) wEn ⟨trivial, trivial⟩ ⟨fun ms1 hl1 ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl1
  set env := En.envAt k ((rcOf c c.s m σ' h' tb').gE X0) m with henv
  have hS1 := seg_write_leaf P0 (more := []) rfl rEn hEn (RowKit.RC.Loc.seg P0.toLoc) hm hok (by decide)
  have hv : ∀ j, 18 ≤ j → j ≠ 20 → j ≠ 27 → j ≠ 33 → env.vars j = X0 j := hgx
  have hk : ∀ j, 18 ≤ j → j ≠ 20 → j ≠ 27 → j ≠ 33 → j ≠ 30 → j ≠ 55 → j ≠ 56 → j ≠ 52 →
      gOf σEn env j = X0 j := fun j h1 h2 h3 h4 h5 h6 h7 h8 ↦
    (gOf_keep (σEn_lookup h5 h6 h7 h8)).trans (hv j h1 h2 h3 h4)
  have h30 : gOf σEn env 30 = BitVec.ofNat 64 (cells.getD 0 0) := by
    show (sv σEn 30).eval env = _
    rw [show sv σEn 30 = cellS 0 from rfl]
    exact cellS_eval ((hv 100 (by decide) (by decide) (by decide) (by decide)).trans
      (by rw [hX0]; exact xEn_cell c out cells m (t := 0) (by decide))) (hcl 0 (by decide))
  have hE := RowKit.RC.next (B := E) (Q' := (rcOf c c.s m σ' h' tb').qE (cells.getD 0 0)) hEn hm
    hpc hok hcov hhi (by decide) (fresh2_none (by simp [E, RowKit.entryOf, RowKit.mkCut, rs0]))
    (fun q hq ↦ by simp [E, RowKit.entryOf, RowKit.mkCut] at hq) rfl
    ⟨h30, σ', h', tb', hS1, trivial⟩
  have hr13 : (reg m .r13).toNat = opWord c 1 4 := D.r13
  have hrbp : reg m .rbp = BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [D.rbp, FrameAddress.toNat_ofNat_lt (by
      have := opWord_lt c 4
      have := Nat.div_le_self (opWord c 4 4) (2 ^ 8)
      omega)]
  refine .done _ (.inl ⟨σ', h', tb', _, P0, hE, {
    g55 := rfl, g56 := rfl, limbs := fun j hj ↦ absurd hj (Nat.not_lt_zero _),
    cells := fun j hj ↦ ?_, cnts := fun j hj ↦ ?_, g50 := ?_, g52 := ?_, g54 := ?_, g57 := ?_, g58 := ?_, g59 := ?_ },
    fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩)
  · rw [hk (cellG j) (by unfold cellG; omega) (by unfold cellG; omega) (by unfold cellG; omega)
      (by unfold cellG; omega) (by unfold cellG; omega) (by unfold cellG; omega)
      (by unfold cellG; omega) (by unfold cellG; omega), hX0]
    exact xEn_cell c out cells m hj
  · rw [hk (cntG j) (by unfold cntG; omega) (by unfold cntG; omega) (by unfold cntG; omega)
      (by unfold cntG; omega) (by unfold cntG; omega) (by unfold cntG; omega)
      (by unfold cntG; omega) (by unfold cntG; omega), hX0, xEn_cnt]
    rfl
  · rw [hk 50 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hX0, xEn, ↓reduceIte]
    exact hr13
  · show ((sv σEn 52).eval env).toNat = _
    rw [show sv σEn 52 = .un .trunc .W32 (.var 51) from rfl]
    show (UnOp.apply .trunc .W32 (env.vars 51)).toNat = _
    rw [hv 51 (by decide) (by decide) (by decide) (by decide)]
    simp only [hX0, xEn, show (51 : Nat) ≠ 50 by decide, ↓reduceIte]
    rw [hrbp, RowKit.trunc32 (by have := opWord_lt c 4; have := Nat.div_le_self (opWord c 4 4) (2 ^ 8); omega),
      FrameAddress.toNat_ofNat_lt (by have := opWord_lt c 4; have := Nat.div_le_self (opWord c 4 4) (2 ^ 8); omega)]
  · rw [hk 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hX0, xEn, ↓reduceIte]
    exact toNat_ofNat_of_wordAt D.fpW le_rfl
  · rw [hk 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hX0, xEn, ↓reduceIte]
    exact toNat_ofNat_of_wordAt D.w1080 (by decide)
  · rw [hk 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hX0, xEn, ↓reduceIte]
    exact toNat_ofNat_of_wordAt D.w1320 le_rfl
  · rw [hk 59 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    simp only [hX0, xEn, ↓reduceIte]
    exact toNat_ofNat_of_wordAt D.outW le_rfl

/-! ## The reads -/

/-- **The reads** (`ReadsSpec`), given `ExecError::new`'s path to `KeccakInput`'s exit
(`ReadErr`), the code placed at `k`, `over`'s and the pending counts' `grow_one`'s contracts. -/
theorem reads_spec_of (hp : Under ρ k c.toHCtx) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S)
    (hErr : ReadErr ρ k c la hk ks) : ReadsSpec ρ k c la hk ks := by
  intro mo tail b8 cap out x flags cells m P hside hcells D hrm
  refine (en_loop hp P hcells D).bindR fun ms h ↦ ?_
  rcases h with ⟨σ, h, tb, g, L⟩ | hs
  · exact loop_goal hp hO hG hErr P hcells hside.room hrm P.toOpPre.pending.2 17 0 rfl (by decide)
      m σ h tb g ms L
  · exact .done _ (.inr (.inr hs))

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
