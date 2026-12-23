module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsO

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the store's tests

From the slot's cell (`cell`): not written, the bit stored (`PutKit.store_leaf`, to `stored`);
written, another word, the flag `abandoned` set (`PutKit.conflict_leaf`, to `exit`); written, the
same word, its zero lanes rewritten as they were (`PutKit.same_leaf`, to `exit`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx AtP PC PT PX Gh cx LaneSym cell_regions
  store_leaf conflict_leaf same_leaf)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (load_word state_eval lane_eval eq64_eval
  word_eq_iff)

public section

variable [Host] {k : Nat} {X : PCtx}

omit [Host] in
/-- `cell`'s own dirty ranges are covered at `exit`. -/
theorem ok_CX0 : dirtyRs.all (covered [] [] cell exit) = true := by
  have h := ok_CX1.2
  rw [List.all_append, Bool.and_eq_true] at h
  exact h.1

/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH cell (PC X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X stored (PT X fr) st' ∨ AtP k X exit (PX X fr) st') st := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hcell : CellAt st.data.dmem (g 22) (cx X) := hcell
  have hb2 : (cell.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [cell_regions (A := cell) (os := alOs) ⟨rfl, rfl, rfl⟩ hg]; rfl)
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
      Match (cell.envAt k g st.data) S st'.data → st'.pc = Host.addrOf (k + 2949) →
      Eventually (step1 Host.exe)
        (fun st' ↦ AtP k X stored (PT X fr) st' ∨ AtP k X exit (PX X fr) st') st' :=
    fun hw hne hok hab hm hpc ↦ .done _ (.inr (conflict_leaf H.toLPre (A := cell) (B := exit)
      ⟨rfl, rfl, rfl⟩ rfl (D := dirtyRs) rfl ⟨rfl, rfl, rfl⟩ rfl hA hw hne hok ok_CX1.2 hab hm hpc))
  refine hA.walk hp wC ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eW, n0, n1, e2, and_true] at hcd <;> simp at hcd
  · obtain ⟨c0, c1, c2, c3⟩ := ok_C_store
    exact .done _ (.inl (store_leaf H.toLPre (A := cell) (B := stored) ⟨rfl, rfl, rfl⟩ rfl
      (D := dirtyRs) rfl ⟨rfl, rfl, rfl⟩ rfl hA hcd ok_C_r12 ok_CT.1 ok_CT.2 c0 c1 c2 c3 ok_C_keep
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

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
