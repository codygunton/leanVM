module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put.Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), its `put`: the leaves

The copy's walks dispatched to `PutKit.Leaves`. From `ens`: the own test (the not-own flag in r14), the page table's bound (the
bounds panic, 9665, dead: an own cell lies in the pages), then an own cell's page slot (`pg_leaf`, `pgSlot_cell`) or any other's
`Segment::over` (`over_leaf`), to the slot's cell (`cell`); the store's tests (`store_leaf`,
`conflict_leaf`, `same_leaf`); the event (`own_leaf`, `room_leaf`, `grow_leaf`, `evSlot_leaf`,
`push_leaf`); `spread` (`spread_leaf`, `keep_leaf`). `put_run`: from `ens`, `put` done at `exit`,
or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx LPre AtP PN PP PC PT PG PV PL PX Gh cx LaneSym
  own_evals pg_leaf pgCell_leaf over_leaf offV_eval idxT_eval own_lt cell_regions
  store_leaf conflict_leaf same_leaf flag_eval own_leaf room_leaf grow_leaf gret_leaf evSlot_leaf
  push_leaf put_s3 s3 s3_seg_own keep_leaf spread_leaf)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (outFlag_low own_false own_true1 own_true2
  load_word state_eval lane_eval eq64_eval word_eq_iff linked_eval)

@[expose] public section

/-- The frame ranges the loop's piece writes: the value at `192(%rsp)`, the bits' base's `u32` at
`808(%rsp)` (after the last digit). -/
def fr : List (Nat × Nat) := [(192, 24), (808, 4)]

/-- **A copy's facts**: the kit's (`LPre`), the word's zero lanes. -/
structure PPre [Kraken.Labels] (X : PCtx) : Prop extends LPre X fr [] where
  v1 : X.v.c1.lane.toNat = 0
  v2 : X.v.c2.lane.toNat = 0

end

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH pgSlot (PP X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X cell (PC X fr)) st :=
  hA.walk hp wP ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H.toLPre (A := pgSlot) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_PC.1 ok_PC.2 (by rw [ok_P_rax]; rfl) hl.1 hl.2.2), trivial⟩

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry (`over`'s). The page table's bound (the bounds
panic, 9665) is dead: an own cell lies in the pages (`hpg`). -/
theorem ens_next (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S) (H : PPre X)
    (hpg : ∀ t, X.d.s.own t = true → t / pageCells < X.d.n) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ens (PN X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X pgSlot (PP X fr) st' ∨ AtP k X cell (PC X fr) st' ∨ AtStop st') st := by
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨eA, eB, eC, eI⟩ := own_evals H.toLPre (env := ens.envAt k g st.data) hg (.reg .rdx)
    (.reg .rcx)
  have fl : low .W8 (flagT.eval (ens.envAt k g st.data)) =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8 else 1#8 :=
    outFlag_low (.reg .r14) (.reg .rax) h33 hg.own2 hg.own3 (by omega) ho2 ho3
  have fl0 : X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2 →
      ((rg wN.S2 .r14).eval (ens.envAt k g st.data)).setWidth 8 = 0#8 := fun h ↦ by
    rw [ok_N_regs.2.1]
    exact fl.trans (by simp [h.1, h.2])
  have fl1 : ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) →
      ((rg wN.S0 .r14).eval (ens.envAt k g st.data)).setWidth 8 = 1#8 := fun h ↦ by
    rw [ok_N_regs.1]
    refine fl.trans ?_
    by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t
    · have h2 : ¬ X.t < X.d.s.seg.own.2.2 := fun h2 ↦ h ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  have fl4 : ((rg wN.S4 .r14).eval (ens.envAt k g st.data)).setWidth 8 = 0#8 := by
    rw [ok_N_regs.2.2.2.2.1]
    rfl
  have off : (rg wN.S2 .rax).eval (ens.envAt k g st.data) =
      BitVec.ofNat 64 (32 * (X.t % 65536)) ∧
      (rg wN.S4 .rax).eval (ens.envAt k g st.data) = BitVec.ofNat 64 (32 * (X.t % 65536)) := by
    rw [ok_N_regs.2.2.1, ok_N_regs.2.2.2.2.2.1]
    exact ⟨offV_eval h33 (by omega), offV_eval h33 (by omega)⟩
  have idx : (rg wN.S2 .rcx).eval (ens.envAt k g st.data) = BitVec.ofNat 64 (X.t / 65536) ∧
      (rg wN.S4 .rcx).eval (ens.envAt k g st.data) = BitVec.ofNat 64 (X.t / 65536) := by
    rw [ok_N_regs.2.2.2.1, ok_N_regs.2.2.2.2.2.2]
    exact ⟨idxT_eval h33 (by omega), idxT_eval h33 (by omega)⟩
  have over_ : ∀ st', (X.t < X.d.s.seg.own.1.1 ∨ X.d.s.seg.own.1.2 ≤ X.t) →
      ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) →
      Match (ens.envAt k g st.data) wN.S0 st'.data →
      Stop.Ok (ens.envAt k g st.data) k st' (.call overLabel 4122) →
      Eventually (step1 Host.exe)
        (fun st' ↦ AtP k X pgSlot (PP X fr) st' ∨ AtP k X cell (PC X fr) st' ∨ AtStop st') st' :=
    fun st' h1 h2 hm hpc ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_NO
      exact (over_leaf hO H.toLPre (A := ens) (B := cell) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl
        rfl hA rfl (own_false h1 h2) hok hlim hcov hrsp hrdi hrsi (fl1 h2) hm hpc).mono
        fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  refine hA.walk hp wN ⟨rfl, trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eC, eI, decide_eq_true_eq, decide_eq_false_iff_not,
      not_not, and_true] at hcd
  · exact over_ st' (by omega) (by omega) hm hpc
  · have : X.t / pageCells < X.d.n := hpg _ (own_true2 ⟨by omega, by omega⟩)
    simp only [pageCells] at this
    omega
  · exact .done _ (.inl (pg_leaf H.toLPre (A := ens) (B := pgSlot) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl ok_NP2.1 ok_NP2.2 off.1 idx.1 (fl0 (by omega))
      (own_true2 (by omega)) (by omega) hm hpc))
  · exact over_ st' (by omega) (by omega) hm hpc
  · have : X.t / pageCells < X.d.n := hpg _ (own_true2 ⟨by omega, by omega⟩)
    simp only [pageCells] at this
    omega
  · exact .done _ (.inl (pg_leaf H.toLPre (A := ens) (B := pgSlot) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl ok_NP2.1 ok_NP2.2 off.1 idx.1 (fl0 (by omega))
      (own_true2 (by omega)) (by omega) hm hpc))
  · have : X.t / pageCells < X.d.n := hpg _ (own_true1 ⟨by omega, by omega⟩)
    simp only [pageCells] at this
    omega
  · exact .done _ (.inl (pg_leaf H.toLPre (A := ens) (B := pgSlot) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl ok_NP4.1 ok_NP4.2 off.2 idx.2 fl4
      (own_true1 (by omega)) (by omega) hm hpc))

omit [Host] in
/-- `cell`'s own dirty ranges are covered at `exit`. -/
theorem ok_CX0 : dirtyRs.all (covered [] [] cell exit) = true := by
  have h := ok_CX1.2
  rw [List.all_append, Bool.and_eq_true] at h
  exact h.1

/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH cell (PC X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X stored (PT X fr) st' ∨ AtP k X exit (PX X fr) st') st := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hcell : CellAt st.data.dmem (g 22) (cx X) := hcell
  have hb2 : (cell.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [cell_regions (A := cell) (os := []) ⟨rfl, rfl, rfl⟩ hg]; rfl)
  have eW := state_eval hb2 hcell
  have eL : ∀ (o : Nat) (s : Sym) (x y : UInt64),
      WordAt st.data.dmem (g 22 + BitVec.ofNat 64 o) 8 x.toNat →
      s.eval (cell.envAt k g st.data) = y.toBitVec →
      (SBool.cmp .eq .W64 (.load 2 o 8) s).eval (cell.envAt k g st.data) =
        decide (x.toBitVec = y.toBitVec) := fun o s x y hx hy ↦ by
    show CmpOp.apply .eq .W64 ((Sym.load 2 o 8).eval _) (s.eval _) = _
    rw [load_word hb2 hx, hy, lane_eval, eq64_eval]
  have hc0 : WordAt st.data.dmem (g 22 + BitVec.ofNat 64 0) 8 (cx X).word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  have z1 : (Sym.lit 0).eval (cell.envAt k g st.data) = X.v.c1.lane.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [show X.v.c1.lane.toBitVec.toNat = X.v.c1.lane.toNat from rfl, H.v1]; rfl
  have z2 : (Sym.lit 0).eval (cell.envAt k g st.data) = X.v.c2.lane.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [show X.v.c2.lane.toBitVec.toNat = X.v.c2.lane.toNat from rfl, H.v2]; rfl
  have e0 := eL 0 (.var 30) _ _ hc0 hg.v0
  have e1 := eL 8 (.lit 0) _ _ hcell.c1 z1
  have e2 := eL 16 (.lit 0) _ _ hcell.c2 z2
  have hword : (cx X).word = X.v ↔ _ := word_eq_iff
  have n0 : (SBool.cmp .eq .W64 (.load 2 0 8) (.var 30)).not.eval (cell.envAt k g st.data) =
      !decide ((cx X).word.c0.lane.toBitVec = X.v.c0.lane.toBitVec) := by
    show (!_) = _; rw [e0]
  have n1 : (SBool.cmp .eq .W64 (.load 2 8 8) (.lit 0)).not.eval (cell.envAt k g st.data) =
      !decide ((cx X).word.c1.lane.toBitVec = X.v.c1.lane.toBitVec) := by
    show (!_) = _; rw [e1]
  have conflict : ∀ {S : SState} {st' : MachineState}, (cx X).state = .written →
      (cx X).word ≠ X.v → edgeOk2 [] cell exit 2 S limAb = true →
      (∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i)) →
      Match (cell.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + 4012) →
      Eventually (step1 Host.exe)
        (fun st' ↦ AtP k X stored (PT X fr) st' ∨ AtP k X exit (PX X fr) st') st' :=
    fun hw hne hok hab hm hpc ↦ .done _ (.inr (conflict_leaf H.toLPre (A := cell) (B := exit)
      ⟨rfl, rfl, rfl⟩ rfl (D := dirtyRs) rfl ⟨rfl, rfl, rfl⟩ rfl hA hw hne hok ok_CX1.2 hab hm hpc))
  refine hA.walk hp wC ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eW, n0, n1, e2, and_true] at hcd <;> simp at hcd
  · obtain ⟨c0, c1, c2, c3⟩ := ok_C_store
    exact .done _ (.inl (store_leaf H.toLPre (A := cell) (B := stored) ⟨rfl, rfl, rfl⟩ rfl
      (D := dirtyRs) rfl ⟨rfl, rfl, rfl⟩ rfl hA hcd ok_C_old ok_CT.1 ok_CT.2 c0 c1 c2 c3 ok_C_keep
      LaneSym.v0 (LaneSym.zero H.v1) (LaneSym.zero H.v2) hm hpc))
  · exact conflict hcd.2 (fun h ↦ hcd.1 (hword.1 h).1) ok_CX1.1 ok_C_ab.1 hm hpc
  · exact conflict hcd.2.2 (fun h ↦ hcd.1 (hword.1 h).2.1) ok_CX2 ok_C_ab.2.1 hm hpc
  · exact .done _ (.inr (same_leaf H.toLPre (A := cell) (B := exit) ⟨rfl, rfl, rfl⟩ rfl
      (D := dirtyRs) rfl ⟨rfl, rfl, rfl⟩ rfl hA hcd.2.2.2 (hword.2 ⟨hcd.2.2.1, hcd.2.1, hcd.1⟩)
      ok_CX3 ok_CX0
      (fun i hi ↦ by have := ok_C_same i (by omega); rwa [Nat.mod_eq_of_lt hi] at this)
      (fun i hi ↦ by
        have := ok_C_same (8 + i) (by omega)
        rwa [show 8 + (8 + i) = 16 + i by omega, show (8 + i) % 8 = i by omega] at this)
      (LaneSym.zero H.v1) (LaneSym.zero H.v2) hm hpc))
  · exact conflict hcd.2.2.2 (fun h ↦ hcd.1 (hword.1 h).2.2) ok_CX4 ok_C_ab.2.2 hm hpc

/-- **Back from `grow_one`**: from `gret`, to `grow`, nothing written. -/
theorem gret_grow (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH gret (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X grow (PG X fr)) st :=
  hA.walk hp wR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (gret_leaf H.toLPre (A := gret) (B := grow) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA ok_RG.1
      ok_RG.2 hl.1 hl.2.2), trivial⟩

/-- **The event's place**: from `grow`, the new event's 32 bytes in the events' block
(`evSlot`). -/
theorem grow_next (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH grow (PG X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X evSlot (PV X fr)) st :=
  hA.walk hp wG ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H.toLPre (A := grow) (B := evSlot) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
      ok_G_regs.1 ok_G_regs.2 ok_GV.1 ok_GV.2 hl.1 hl.2.2), trivial⟩

/-- **The event pushed**: from `evSlot`, the event `Put(t, v)` and the length plus one written,
to `linked`. -/
theorem ev_next (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH evSlot (PV X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X linked (PL X fr)) st := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := ok_V_push
  exact hA.walk hp wV ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H.toLPre (A := evSlot) (B := linked) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA
      ok_VL.1 ok_VL.2 p0 p1 p2 p3 p4 p5 LaneSym.v0 (LaneSym.zero H.v1) (LaneSym.zero H.v2) hl.1
      hl.2.2), trivial⟩

/-- **The event `Put`**: from the cell stored, an own cell to `linked`; any other's event pushed
(through `grow_one<Event>` if the events' `Vec` is full), then `linked`; or a stop entry in
`grow_one`. -/
theorem stored_next (hp : Placed code k)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH stored (PT X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X linked (PL X fr) st' ∨ AtStop st') st := by
  have hfl : PutKit.Flag X (stored.envAt k g st.data).vars :=
    hA.p.2.2.choose_spec.choose_spec.choose_spec.2.2.2
  have eF := flag_eval hfl
  have fromGrow : ∀ st', AtP k X grow (PG X fr) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X linked (PL X fr) st' ∨ AtStop st') st' :=
    fun st' ⟨_, hG'⟩ ↦ ((grow_next hp H hG').bind fun st'' ⟨_, hV⟩ ↦ ev_next hp H hV).mono
      fun _ h ↦ .inl h
  refine hA.walk hp wT ⟨trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eF, and_true] at hcd
  · exact .done _ (.inl (own_leaf H.toLPre (A := stored) (B := linked) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl hA hcd ok_TL.1 ok_TL.2 hm hpc))
  · simp only [SBool.eval, Bool.not_eq_eq_eq_not, Bool.not_true] at hcd
    have hown : X.d.s.own X.t = false := by simpa using hcd.2
    exact fromGrow st' (room_leaf H.toLPre (A := stored) (B := grow) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl hA hown ok_T_len.1 ok_TG.1 ok_TG.2 hm hcd.1 hpc)
  · have hown : X.d.s.own X.t = false := by simpa using hcd.2
    obtain ⟨hok, hlim, hcov, hrsp, hrdi⟩ := ok_TGc
    exact (grow_leaf hG H.toLPre (A := stored) (B := gret) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl
      hA hown ok_T_len.2 hok hlim hcov hrsp hrdi hm hpc).bind fun st'' h ↦
      h.elim (fun ⟨_, hR⟩ ↦ (gret_grow hp H hR).bind fun st3 h3 ↦ fromGrow st3 h3)
        fun h ↦ .done _ (.inr h)

/-- **After `spread`**: to `exit`. -/
theorem spread_exit (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH afterSpread (PX X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X exit (PX X fr)) st :=
  hA.walk hp wS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (keep_leaf H.toLPre (A := afterSpread) (B := exit) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl
      (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 hA id ok_SX.1 ok_SX.2 hl.1
      hl.2.2), trivial⟩

/-- **`spread` if the cell was linked**: from `linked`, `put` done at `exit` (through
`Segment::spread` for a linked cell), or a stop entry in `spread`. -/
theorem linked_next (hp : Placed code k) (hSp : SpreadSpec X.d.rt X.d.S) (H : PPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH linked (PL X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X exit (PX X fr) st' ∨ AtStop st') st := by
  obtain ⟨hg, -, -, -, -, -, hw, h48⟩ := hA.p
  have eL := linked_eval (E := linked.envAt k g st.data) h48
  have spread_ : ∀ {st' : MachineState},
      (PutKit.cx X).state = .linked → Match (linked.envAt k g st.data) wL.S0 st'.data →
      Stop.Ok (linked.envAt k g st.data) k st' (.call spreadLabel 4161) →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X exit (PX X fr) st' ∨ AtStop st') st' :=
    fun hcd hm hpc ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_LS
      refine (spread_leaf hSp H.toLPre (A := linked) (B := afterSpread) ⟨rfl, rfl, rfl⟩ rfl
        ⟨rfl, rfl, rfl⟩ rfl (vo := 192) (by decide)
        (fun w hw ↦ List.mem_append_right frameWords hw) hA hcd hok hlim hcov hrsp
        hrdi hrsi (by rw [hrdx]; rfl) hm hpc).bind fun st'' h ↦ ?_
      rcases h with ⟨_, hS⟩ | h
      · exact (spread_exit hp H hS).mono fun _ h ↦ .inl h
      · exact .done _ (.inr h)
  have keep_ : ∀ {st' : MachineState},
      (PutKit.cx X).state ≠ .linked → Match (linked.envAt k g st.data) wL.S1 st'.data →
      st'.pc = Host.addrOf (k + 4012) →
      Eventually (step1 Host.exe) (fun st' ↦ AtP k X exit (PX X fr) st' ∨ AtStop st') st' :=
    fun hne hm hpc ↦ by
      have hput : X.d.s.put X.t X.v = s3 X := by
        rw [put_s3 hw]; simp [hne]
      exact .done _ (.inl (keep_leaf H.toLPre (A := linked) (B := exit) ⟨rfl, rfl, rfl⟩
        ⟨rfl, rfl, rfl⟩ rfl hput s3_seg_own hA
        (fun ⟨hg, hdf, σ2, h2, tb2, hs, _⟩ ↦ ⟨hg, hdf, σ2, h2, tb2, hs, trivial⟩) ok_LX.1 ok_LX.2
        hm hpc))
  refine hA.walk hp wL ⟨rfl, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eL, and_true] at hcd
  · exact spread_ (by simpa using hcd) hm hpc
  · exact keep_ (by simpa using hcd) hm hpc

/-- **The copy**: from `ens`, `put` done at `exit`, or a stop entry. -/
theorem put_run (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadSpec X.d.rt X.d.S) (H : PPre X)
    (hpg : ∀ t, X.d.s.own t = true → t / pageCells < X.d.n) {st : MachineState}
    (hN : AtP k X ens (PN X fr) st) :
    Eventually (step1 Host.exe) (fun st ↦ AtP k X exit (PX X fr) st ∨ AtStop st) st := by
  have fromCell : ∀ st, AtP k X cell (PC X fr) st →
      Eventually (step1 Host.exe) (fun st ↦ AtP k X exit (PX X fr) st ∨ AtStop st) st :=
    fun _ ⟨_, hC⟩ ↦ (cell_next hp H hC).bind fun _ h ↦ h.elim
      (fun ⟨_, hT⟩ ↦ (stored_next hp hG H hT).bind fun _ h ↦ h.elim
        (fun ⟨_, hL⟩ ↦ linked_next hp hSp H hL) fun h ↦ .done _ (.inr h))
      fun h ↦ .done _ (.inl h)
  obtain ⟨_, hN⟩ := hN
  refine (ens_next hp hO H hpg hN).bind fun st h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cell hp H hP).bind fromCell
  · exact fromCell st h
  · exact .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Put
