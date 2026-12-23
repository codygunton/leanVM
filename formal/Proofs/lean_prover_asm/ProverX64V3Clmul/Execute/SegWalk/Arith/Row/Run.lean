module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.DrainRun
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Evals

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: `bump(ac)` and the drain, composed

- `own_iff`, `tag_eval`: the entry's own tests and the table's test, as the model's;
- `to_tag`: from the piece's entry, `bump(ac)` (an own cell through its page, any other through
  `Segment::over` and the pending count) to the table's drain start (`tagCut`), or a stop entry;
- `to_drained`: on through the drain (`drain_run`) to its end (`drainedCut`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (own_evals fixupGrowOneSym)

public section

theorem own_iff {T : Type} (s : SegMem T) (c : Nat) :
    s.own c = true ↔ (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2) ∨
      (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2) := by
  simp [SegMem.own, ProverAsm.Model.Segments.inRange, Nat.ble_eq, Nat.blt_eq]

/-- The table's test on the tag's byte: `XOR`'s tag is `0`. -/
theorem tag_eval [Kraken.Labels] {E : Env} {isXor : Bool}
    (h : E.vars 32 = BitVec.ofNat 64 (tagOf isXor)) :
    (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 32)) (.lit 0)).eval E = isXor := by
  show CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (E.vars 32)) (BitVec.ofNat 64 0) = _
  rw [h]
  cases isXor <;> decide

end

public section

variable [Host] {k : Nat} {r : RC}

/-- The table's test at a cut whose ghost 32 is the tag. -/
theorem tag_at {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {isXor : Bool}
    (h : g 32 = BitVec.ofNat 64 (tagOf isXor)) :
    (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 32)) (.lit 0)).eval (B.envAt k g d) = isXor :=
  tag_eval h

theorem tagNot_at {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {isXor : Bool}
    (h : g 32 = BitVec.ofNat 64 (tagOf isXor)) :
    (SBool.not (.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 32)) (.lit 0))).eval (B.envAt k g d) =
      !isXor := by
  show (!_) = _
  rw [tag_eval h]

namespace RC

/-- A leaf at the bounds panic (9665): a stop entry. -/
theorem panic_leaf (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k entry r.qE g st) {st' : MachineState}
    (hm : Match (entry.envAt k g st.data) wEntry.S2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9665)) {X : MachineState → Prop} :
    Eventually (step1 Host.exe) (fun st ↦ X st ∨ AtStop st) st' := by
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨h0, -⟩ := env_gh (k := k) (B := entry) (more := []) rfl hg (d := st.data)
  obtain ⟨d', pc'⟩ := st'
  simp only at hpc hm
  subst hpc
  exact (stop_at hA h0 hm rsp_stops.1 fun m h1 h2 ↦ stop898 hp h1 h2).mono fun _ h ↦ .inr h

/-- **From the overlay cell to the table's drain**: `overRet`, the pending count pushed. -/
theorem over_tag (P : r.Pre) (hp : Placed code k)
    (hG : GrowOneSpecFor Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k overRet r.qOver g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (tagCut r.T) r.qTag g' st') ∨ AtStop st') st := by
  have pend : ∀ g1 st1, r.At k pendCut r.qPend g1 st1 → Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (tagCut r.T) r.qTag g' st') ∨ AtStop st') st1 := by
    intro g1 st1 hP
    refine hP.walk hp wPend ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    have hS := pend_store P hP hm hpc
    obtain ⟨hg, -⟩ := hS.p
    have h32 := hg.tag
    refine hS.walk hp wPendS ⟨trivial, trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
    all_goals
      obtain ⟨hm, hc, hpc⟩ := hl
      have hc' := hc.1
      dsimp only at hc'
      rw [tagNot_at h32] at hc'
    · -- `MUL`
      have hx : r.isXor = false := by simpa using hc'
      refine .done _ (.inl ⟨_, pend_tag P hS hm (by rw [hpc, RC.T, hx]; rfl)⟩)
    · -- `XOR`
      have hx : r.isXor = true := by simpa using hc'
      refine .done _ (.inl ⟨_, pend_tag P hS hm (by rw [hpc, RC.T, hx]; rfl)⟩)
  refine hA.walk hp wOver ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact pend _ _ (over_pend P hA hm hc hpc)
  · obtain ⟨hm, -, hpc⟩ := hl
    refine (over_grow P hG hA hm hpc).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact pend _ _ h2
    · exact .done _ (.inr h2)

/-- **From an own cell's page to the table's drain.** -/
theorem page_tag (P : r.Pre) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k pageCut r.qPage g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (tagCut r.T) r.qTag g' st') ∨ AtStop st') st := by
  refine hA.walk hp wPage ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hC := page_cell P hA hm hpc
  obtain ⟨hg, -⟩ := hC.p
  have h32 := hg.tag
  refine hC.walk hp wCell ⟨trivial, trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, fun st2 hl ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, hc, hpc⟩ := hl
    have hc' := hc.1
    dsimp only at hc'
    rw [tag_at h32] at hc'
  · refine .done _ (.inl ⟨_, cell_tag P hC hm (by rw [hpc, RC.T, hc']; rfl)⟩)
  · refine .done _ (.inl ⟨_, cell_tag P hC hm (by rw [hpc, RC.T, hc']; rfl)⟩)

/-- **`bump(ac)`**: from the piece's entry to the table's drain start, or a stop entry. -/
theorem to_tag (P : r.Pre) (hp : Placed code k) (hO : OverSpec r.c.rt r.c.S)
    (hG : GrowOneSpecFor Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (tagCut r.T) r.qTag g' st') ∨ AtStop st')
      ⟨r.m, Host.addrOf (k + 9257)⟩ := by
  have hA := entry_at (k := k) P (Q := r.qE) ⟨r.σ, r.h, r.tb, P.seg, trivial⟩
  obtain ⟨hg, -, σc, hc, tbc, hS, -⟩ := hA.p
  set E := entry.envAt k r.gE r.m with hE
  have L : SegLoads E hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have h30 : E.vars 30 = BitVec.ofNat 64 r.ac := hg.ac
  obtain ⟨o1, o2, o3, o4, o5⟩ := own_evals L h30 (ac_lt P)
  have own_t : ∀ {lo hi c : Nat}, lo ≤ c → c < hi → (lo ≤ c ∧ c < hi) := fun a b ↦ ⟨a, b⟩
  -- a leaf to `Segment::over`
  have over : ∀ {S}, S = wEntry.S0 ∨ S = wEntry.S1 → ∀ st1, Match E S st1.data →
      Stop.Ok E k st1 (.call overLabel 9352) → r.s.own r.ac = false →
      Eventually (step1 Host.exe)
        (fun st' ↦ (∃ g', r.At k (tagCut r.T) r.qTag g' st') ∨ AtStop st') st1 := by
    intro S hS0 st1 hm hpc hown
    refine (entry_over P hO hA hS0 hm hpc hown).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact over_tag P hp hG h2
    · exact .done _ (.inr h2)
  -- a leaf to the page
  have page : ∀ st1, Match E wEntry.S2 st1.data → st1.pc = Host.addrOf (k + pageCut.i) →
      r.s.own r.ac = true → r.ac / pageCells < r.c.n →
      Eventually (step1 Host.exe)
        (fun st' ↦ (∃ g', r.At k (tagCut r.T) r.qTag g' st') ∨ AtStop st') st1 :=
    fun st1 hm hpc hown hpg ↦ page_tag P hp (entry_page P hA hm hpc hown hpg)
  refine hA.walk hp wEntry
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk E _ at hc <;>
    simp only [CondsOk, AllOf, o1, o2, o3, o4, o5, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact over (.inl rfl) st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over (.inr rfl) st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact panic_leaf hp hA hm hpc
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact panic_leaf hp hA hm hpc
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact over (.inl rfl) st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over (.inr rfl) st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact panic_leaf hp hA hm hpc
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)

/-- **`bump(ac)` and the drain**: from the piece's entry to the drain's end, or a stop entry. -/
theorem to_drained (P : r.Pre) (hp : Placed code k) (hO : OverSpec r.c.rt r.c.S)
    (hG : GrowOneSpecFor Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S)
    (hF : GrowOneSpecFor fixupGrowOneSym 12 4 r.c.rt r.c.S) (hrl : r.s.seg.rows r.t < 2 ^ 32) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', r.At k (drainedCut r.T) r.qDrained g' st') ∨ AtStop st')
      ⟨r.m, Host.addrOf (k + 9257)⟩ := by
  refine (to_tag P hp hO hG).bind fun st h ↦ ?_
  rcases h with ⟨g, hA⟩ | h
  · rcases hT : r.isXor
    · have hTr : r.T = mulT := by rw [RC.T, hT]; rfl
      rw [hTr] at hA ⊢
      exact drain_run P (.inl rfl) hTr hrl tblWM hp hF hA
    · have hTr : r.T = xorT := by rw [RC.T, hT]; rfl
      rw [hTr] at hA ⊢
      exact drain_run P (.inr rfl) hTr hrl tblWX hp hF hA
  · exact .done _ (.inr h)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
