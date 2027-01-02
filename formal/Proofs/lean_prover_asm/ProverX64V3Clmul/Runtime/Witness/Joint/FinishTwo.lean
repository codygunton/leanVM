import ProverX64V3Clmul.Runtime.Witness.Joint.C6Fixups
import ProverX64V3Clmul.Runtime.StopAbort
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy

/-!
# P.05: `finish` to its call of `RowSet::append`, with two threads

**`finish_append_two`**: all premises of the last clause of `P05SegmentFinishFixed` (`finish_to_append_abort`) hold at one state at directive 3625 of `segments::run`, that of `C6Fixups.lean`: the placed code, the library, and what the
fixups' pass and the count pass need. `finish_appends_two`: the clause applied there.

**What it does not show**: that a run of the prover comes to this state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Fixups

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness ProverAsm.Statement.RawVec
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.TwoState (Quiet Win)
open ProverAsm.Witness.WarmProve (scW cellW)
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Trace.Append (Tbl)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

theorem cntvt_quiet : Quiet Cnt.cntVt ∧ (Cnt.cntVt, vtableCall, finishCountsTrampoline) ∈ proveImageAll.slots := by
  unfold TwoState.Quiet
  decide +kernel

/-- The three counts of the one pc: the run's and each output's. -/
theorem count_at {x : Nat} (hx : x < 3) : (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x).toNat = if x = 0 then 0x20002180 else if x = 1 then 0x10000B20 else 0x10000F20 := by
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  · decide
  · decide
  · decide

section
variable [End] {q : BitVec 64}

theorem cnt_at (h : (fF).CntW q) : (0x20002180 ≤ q.toNat ∧ q.toNat < 0x20002184) ∨ (0x10000B20 ≤ q.toNat ∧ q.toNat < 0x10000B24) ∨ (0x10000F20 ≤ q.toNat ∧ q.toNat < 0x10000F24) := by
  obtain ⟨j, hj, x, -, hx, -, hq⟩ := h
  obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
  have hx : x < 3 := hx
  replace hq : InRange (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x) 4 q := hq
  obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  · exact .inl (rgB hq (by decide))
  · exact .inr (.inl (rgB hq (by decide)))
  · exact .inr (.inr (rgB hq (by decide)))

theorem cnt_cal (h : (fF).CntW q) : Cal q := by
  have := cnt_at h
  rcases this with h | h | h
  · exact .inr (.inl (by omega))
  · exact .inl (by omega)
  · exact .inl (by omega)

/-- **What the count pass needs** besides `FinPre` and `FixPre`; the run's state is at `0x20002100`. -/
theorem cntPre : (fF).CntPre 0x20002100#64 where
  wRs := by show ProverAsm.Runtime.WordAt dF (0x20100000#64 + BitVec.ofNat 64 120) 8 (0x20002100#64).toNat; exact Cells1216.word_off holdsR (by decide) (by decide) rfl
  rsTot := by show ProverAsm.Runtime.WordAt dF (0x20002100#64 + 32#64) 8 (0x20002180#64).toNat; q_at
  rsP := by show ProverAsm.Runtime.WordAt dF (0x20002100#64 + 40#64) 8 1; q_at
  rsNw := by unfold NoWrap; decide
  rsFirm q h := by
    have h1 : 0x20002120 ≤ q.toNat ∧ q.toNat < 0x20002130 := rgB (a := 0x20002100#64 + 32#64) (n := 16) h (by decide)
    exact ⟨still (.inr (.inl (by omega))), fun h ↦ not_pass (by omega) (pass_at h)⟩
  seg _ _ := rfl
  apart :=
    { apart := fun j j' x x' hj hj' hx hx' hne p h h' ↦ by
        obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
        obtain rfl : j' = 0 := Nat.lt_one_iff.1 hj'
        have hx : x < 3 := hx
        have hx' : x' < 3 := hx'
        have hn : x ≠ x' := fun e ↦ hne (by rw [e])
        replace h : InRange (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x) 4 p := h
        replace h' : InRange (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x') 4 p := h'
        have e := count_at hx
        have e' := count_at hx'
        unfold InRange at h h'
        have := p.isLt
        rw [BitVec.toNat_sub, e] at h
        rw [BitVec.toNat_sub, e'] at h'
        obtain rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        all_goals
          obtain rfl | rfl | rfl : x' = 0 ∨ x' = 1 ∨ x' = 2 := by omega
          all_goals first | exact absurd rfl hn | (simp only [reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.one_ne_zero] at h h'; omega)
      cell := fun j hj x hx i hi h ↦ by
        have hc := cnt_cal (q := (fF).cell + BitVec.ofNat 64 i) ⟨j, hj, x, Nat.zero_le _, by omega, by omega, h⟩
        exact absurd (busyF (stat_off (.inr (ProverAsm.Runtime.inRange_add hi)) |> .inl)) (cal_free hc).1 }
  totNw := by show (0x20002180#64).toNat + 4 * 1 < _; decide
  cntNw j hj x hx := by
    obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
    have hx : x < 3 := hx
    show (countAddr 0x20002180#64 (fun j ↦ BitVec.ofNat 64 (itA j)) 0 x).toNat + 4 ≤ _
    rw [count_at hx]
    split <;> (try split) <;> omega
  cnt q h := still (cnt_cal h)
  cntPool _ q h h' := (cal_free (cnt_cal h)).1 (busyF h')
  vt := by
    unfold addrOf
    exact slot_word cntvt_quiet.2
  vtNw := lab_nw cntvt_quiet.1.1 (by decide)
  vtOff q h := by
    have hw : ∃ l, Quiet l ∧ Win l q := ⟨_, cntvt_quiet.1, TwoState.win_of factsS cntvt_quiet.1.1 (by decide) h⟩
    have hl := quiet_low hw
    exact ⟨still (.inr (.inr hw)), fun h ↦ not_pass (by omega) (pass_at h), fun h ↦ by have := scr_at h; omega⟩

/-- Each row's pc is that of the one instruction. -/
theorem srcPcs : (fF).SrcPcs := fun tb j hj c hc i hi ↦ by
  obtain ⟨rfl, rfl⟩ := nc_xor hc
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  refine ⟨0, Nat.zero_lt_one, ?_⟩
  show ProverAsm.Runtime.WordAt dF (BitVec.ofNat 64 (itA j + 0x80) + BitVec.ofNat 64 (Tbl.xor.kind.size * 0) + BitVec.ofNat 64 Tbl.xor.kind.pcOff) 4 0
  rcases two hj with rfl | rfl <;> b_at

end

/-- **All premises of `finish_to_append_abort`**, the last clause of `P05SegmentFinishFixed`, hold at one state, with two threads and two outputs. -/
theorem finish_append_two : ∃ (_ : Host) (F : FinG) (rt : Runtime) (k kt kc : Nat) (sb : BitVec 64 → Prop) (rs : BitVec 64) (st : MachineState), (F.T = 2 ∧ F.L = 2) ∧
    NativeRustcX64.Placed SegmentsRun.code k ∧ NativeRustcX64.Placed ExecuteRunClosure02.code kt ∧ NativeRustcX64.Placed FinishClosure2Closure0.code kc ∧ ClaimDrains rt F.Sd F.cell F.off ∧ 208 ≤ F.Sd ∧ rt.budget ≤ F.Sd ∧
      ReserveStopFew (FailStop (¬ F.LanesFit)) (fun n ↦ F.LanesFit → n < 2 ^ 52) coreReserveSym 200 8 rt F.Sr ∧ MemcpySpec rt F.Sm ∧ RustAllocSpec rt F.Sa ∧ F.FinPre rt ∧ F.FixPre sb ∧ F.CntPre rs ∧ F.SrcPcs ∧
      st.pc = Host.addrOf (k + 3625) ∧ reg st.data .rsp = F.R ∧ st.data.df = false ∧ st.data.dmem = F.d := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_segments
  obtain ⟨kt, hkt⟩ := placed_closure02
  obtain ⟨kc, hkc⟩ := placedS (f := Place.Execute3.fFinishClosure2Closure0) (Place.Lists.in_Execute3 (by simp [Place.Execute3.fns])) (by decide +kernel)
  obtain ⟨_, hr⟩ := placedS (f := Place.Runtime1.fReserveCore) (Place.Lists.in_Runtime1 (by simp [Place.Runtime1.fns])) (by decide +kernel)
  obtain ⟨_, hg⟩ := placedS (f := Place.Runtime1.fFinishGrowCore) (Place.Lists.in_Runtime1 (by simp [Place.Runtime1.fns])) (by decide +kernel)
  obtain ⟨_, ha⟩ := placedS (f := Place.Isa1.fRustcRustAlloc) (Place.Lists.in_Isa1 (by simp [Place.Isa1.fns])) (by decide +kernel)
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -, -⟩ := stand_placed
  have C := fun S ↦ cContracts (B := 64) (S := S) h1 flagsS h2 h3
  obtain ⟨-, hD, -⟩ := stand_contracts (B := 64) (S := 64) (Nat.le_refl _) 208
  have hfit : (fF).LanesFit := fun j hj ↦ by
    rcases two hj with rfl | rfl <;> exact (by decide : (0 : Nat) < 2 ^ 52)
  exact ⟨_, fF, wrt 64, k, kt, kc, sbF, 0x20002100#64, ⟨m567, Host.addrOf (k + 3625)⟩, ⟨rfl, rfl⟩, hk, hkt, hkc, (hD 208 (by decide) (Nat.le_refl _)).claims, Nat.le_refl _, by show 64 ≤ 208; decide,
    fun σ h m hm hc hf ↦ (reserve_core_few hr hg (C 440).malloc (C 440).realloc (Nat.le_refl 568) (by decide) (by decide) (by decide) (by decide) σ h m hm hc (hf hfit)).mono fun _ h ↦ h.imp_right .inl,
    (C 568).memcpy, ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec ha (C 568).malloc (C 552).memalign (Nat.le_refl 568), finPre, fixPre, cntPre, srcPcs, rfl, rfl, rfl, rfl⟩

/-- **So the clause speaks of a run with two threads**: from this state `finish` comes to its call of `RowSet::append`, or the run stops at a failed allocation. -/
theorem finish_appends_two : ∃ (_ : Host) (F : FinG) (st : MachineState), F.T = 2 ∧ F.L = 2 ∧ st.data.dmem = F.d ∧
    Eventually (step1 Host.exe) (fun st' ↦ FailStop (¬ F.LanesFit) st' ∨ st'.pc = Kraken.label! ProverX64V3Clmul.Trace.Append.rowSetAppendSym) st := by
  obtain ⟨_, F, _, _, _, _, _, _, st, ⟨t1, t2⟩, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := finish_append_two
  exact ⟨_, F, st, t1, t2, a17, (finish_to_append_abort a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17).mono fun _ h ↦ h.imp_right (·.1)⟩

#guard_axioms finish_append_two
#guard_axioms finish_appends_two

end ProverX64V3Clmul.Runtime.Witness.Joint.Fixups
