module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsN

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the own test, `over` and the page

From `ens`: the own test (R14 the not-own flag), the page table's bound (the bounds panic, 9665),
then an own cell's page slot (`PutKit.pg_leaf`, then `pgSlot_cell`) or any other's
`Segment::over` (`PutKit.over_leaf`), to the slot's cell (`cell`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx AtP PN PP PC Gh own_evals pg_leaf pgCell_leaf
  over_leaf panic_leaf offT_eval idxT_eval own_lt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (outFlag_low own_false own_true1 own_true2)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH pgSlot (PP X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X cell (PC X fr)) st :=
  hA.walk hp wP ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H.toLPre (A := pgSlot) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_PC.1 ok_PC.2 (by rw [ok_P_rax]; rfl) hl.1 hl.2.2), trivial⟩

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry (the page table's bound, `over`). -/
theorem ens_next (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S) (H : BPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ens (PN X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X pgSlot (PP X fr) st' ∨ AtP k X cell (PC X fr) st' ∨ AtStop st') st := by
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨eA, eB, eC, eI⟩ := own_evals H.toLPre (env := ens.envAt k g st.data) hg (.reg .rsi)
    (.reg .rdx)
  have fl : low .W8 (flagT.eval (ens.envAt k g st.data)) =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8 else 1#8 :=
    outFlag_low (.reg .r14) (.reg .rcx) h33 hg.own2 hg.own3 (by omega) ho2 ho3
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
    exact ⟨offT_eval h33 (by omega), offT_eval h33 (by omega)⟩
  have idx : (rg wN.S2 .rcx).eval (ens.envAt k g st.data) = BitVec.ofNat 64 (X.t / 65536) ∧
      (rg wN.S4 .rcx).eval (ens.envAt k g st.data) = BitVec.ofNat 64 (X.t / 65536) := by
    rw [ok_N_regs.2.2.2.1, ok_N_regs.2.2.2.2.2.2]
    exact ⟨idxT_eval h33 (by omega), idxT_eval h33 (by omega)⟩
  have over_ : ∀ st', (X.t < X.d.s.seg.own.1.1 ∨ X.d.s.seg.own.1.2 ≤ X.t) →
      ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) →
      Match (ens.envAt k g st.data) wN.S0 st'.data →
      Stop.Ok (ens.envAt k g st.data) k st' (.call overLabel 3010) →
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
  · exact panic_leaf hp H.toHFrame (B := ens) (rest := []) rfl hA hg ok_Npanic.1 hm hpc
      fun _ h ↦ .inr (.inr h)
  · exact .done _ (.inl (pg_leaf H.toLPre (A := ens) (B := pgSlot) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl ok_NP2.1 ok_NP2.2 off.1 idx.1 (fl0 (by omega))
      (own_true2 (by omega)) (by omega) hm hpc))
  · exact over_ st' (by omega) (by omega) hm hpc
  · exact panic_leaf hp H.toHFrame (B := ens) (rest := []) rfl hA hg ok_Npanic.1 hm hpc
      fun _ h ↦ .inr (.inr h)
  · exact .done _ (.inl (pg_leaf H.toLPre (A := ens) (B := pgSlot) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl ok_NP2.1 ok_NP2.2 off.1 idx.1 (fl0 (by omega))
      (own_true2 (by omega)) (by omega) hm hpc))
  · exact panic_leaf hp H.toHFrame (B := ens) (rest := []) rfl hA hg ok_Npanic.2 hm hpc
      fun _ h ↦ .inr (.inr h)
  · exact .done _ (.inl (pg_leaf H.toLPre (A := ens) (B := pgSlot) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl ok_NP4.1 ok_NP4.2 off.2 idx.2 fl4
      (own_true1 (by omega)) (by omega) hm hpc))

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
