module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Body
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: the drain

`drain_run`: from the table's drain start (`tagCut`, `bump(ac)` done) the machine reaches the
drain's end (`drainedCut`, `qDrained`: every pending count moved into the fixups) or a stop entry
in `grow_one<Fixup>`. The loop is an induction on the pending counts left, `P0.size - i`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open ProverAsm.Runtime.X64.GrowOneCopies (fixupGrowOneSym)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {E : RunCfg} {k : Nat} {r : DC}

namespace DC

/-- The pending count's address, from the cursor past it. -/
theorem cur_at {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ (25, 8) :: more) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} {ph : VecHdr} {i : Nat}
    (hal : (Sym.var 41).eval (A.envAt k g d) = (A.envAt k g d).base 3 + BitVec.ofInt 64 8) (h41 : g 41 = ph.ptr + BitVec.ofNat 64 (8 * (i + 1))) :
    g 25 = ph.ptr + BitVec.ofNat 64 (8 * i) := by
  have h3 : (A.envAt k g d).regions[3]? = some (g 25, 8) := by rw [RC.regions_gh hrs hg]; rfl
  rw [Env.base_eq h3] at hal
  have e : g 41 = g 25 + BitVec.ofInt 64 8 := hal
  rw [h41, alias8] at e
  exact (add_right_cancel e).symm

/-- **The drain's regions are the run's**: pending count `i` in the pending counts' block. -/
theorem pend_has (hR : E.Ok) (hI : HIn E r.ctx) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData} (hS : r.Seg σc hc sc tbc d)
    {ph : VecHdr} (hph : hc.x.pending = ph) (hPI : r.PendIn ph d) {i : Nat} (hi : i < r.P0.size) {b : BitVec 64} (hb : b = ph.ptr + BitVec.ofNat 64 (8 * i)) :
    Has E d.dmem b 8 := by
  have hcap := hPI.1
  have h := RC.Seg.has hR hI hS (pend_block (hc := hc) (n := i) (by rw [hph]; omega))
  rw [hph] at h
  rw [hb]
  exact h.sub (by dsimp only; omega)

/-- **The drain**: from `tagCut` to `drainedCut`, or a stop entry. -/
theorem drain_run {T : DT} (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (hsD : r.sD = r.s) (P : r.Loc) (hTr : r.T = T)
    (hrl : r.s.seg.rows r.t < 2 ^ 32) (W : DWD T) (hp : Placed code k)
    (hG : GrowOneE E fixupGrowOneSym 12 4 r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k (tagCut T) (r.qTag k) g st) :
    Eventually E.tr
      (fun st' ↦ (∃ g', r.At k (drainedCut T) r.qDrained g' st') ∨ E.Stp st') st := by
  have loop : ∀ n i ph g st, r.P0.size - i = n → r.At k (loopCut T) (r.qLoop ph i) g st →
      Eventually E.tr
        (fun st' ↦ (∃ g', r.At k (drainedCut T) r.qDrained g' st') ∨ E.Stp st') st := by
    intro n
    induction n with
    | zero => intro i ph g st hn hA; exact absurd hA.p.2.2.1 (by omega)
    | succ n ih =>
      intro i ph g st hn hA
      -- a fixup's store: the end, or pass `i + 1`
      have body : ∀ g1 st1, r.At k (bodyCut T) (r.qBody ph i) g1 st1 →
          Eventually E.tr
            (fun st' ↦ (∃ g', r.At k (drainedCut T) r.qDrained g' st') ∨ E.Stp st') st1 := by
        intro g1 st1 hB
        obtain ⟨hg, -, hi', ⟨σc, hc, tbc, hS, hph, hPI, hlt, h26⟩, hL, -⟩ := hB.p
        have h25 := cur_at (k := k) (A := bodyCut T) (more := [(26, 12)]) rfl hg (d := st1.data) (hB.m.aliases (.var 41) 3 8 rfl) hL.1
        refine At2.walkE hR hp hB (RC.cut hR hI (more := [(25, 8), (26, 12)]) rfl ro2_mkCut hg fun q hq ↦ ?_) W.wBody ⟨trivial, trivial, trivial⟩
          ⟨fun st2 hl ↦ ?_, fun st2 hl ↦ ?_, trivial⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact pend_has hR hI hS hph hPI hi' h25
          · rw [h26]
            exact (RC.Seg.has hR hI hS (fix_block hlt)).sub (by dsimp only; omega)
        · obtain ⟨hm, hc, hpc⟩ := hl
          exact .done _ (.inl ⟨_, body_done P hTr hrl W hB hm hc hpc⟩)
        · obtain ⟨hm, hc, hpc⟩ := hl
          exact ih (i + 1) ph _ st2 (by omega) (body_loop P hTr hrl W hB hm hc hpc)
      obtain ⟨hg, -, hi', ⟨σc, hc, tbc, hS, hph, hPI, -⟩, -⟩ := hA.p
      refine At2.walkE hR hp hA (RC.cut hR hI (more := [(25, 8)]) rfl ro2_mkCut hg fun q hq ↦ by
        rw [List.mem_singleton.1 hq]; exact pend_has hR hI hS hph hPI hi' (loop_cell hA).1) W.wLoop ⟨trivial, rfl, trivial⟩
        ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
      · obtain ⟨hm, hc, hpc⟩ := hl
        exact body _ _ (loop_body P W hA hm hc hpc)
      · obtain ⟨hm, hc, hpc⟩ := hl
        refine (loop_grow hF hI hsD P W hG hA hm hc hpc).bindR fun st2 h2 ↦ ?_
        rcases h2 with hG2 | hs
        · obtain ⟨hg, -, hi', ⟨σc, hc, tbc, hS, hph, hPI, -⟩, hL, -⟩ := hG2.p
          refine At2.walkE hR hp hG2 (RC.cut hR hI (more := [(25, 8)]) rfl ro2_mkCut hg fun q hq ↦ by
            rw [List.mem_singleton.1 hq]
            exact pend_has hR hI hS hph hPI hi' (cur_at (k := k) (A := grownCut T) (more := []) rfl hg (d := st2.data) (hG2.m.aliases (.var 41) 3 8 rfl) hL.1)) W.wGrown ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
          obtain ⟨hm, -, hpc⟩ := hl
          exact body _ _ (grown_body P W hG2 hm hpc)
        · exact .done _ (.inr hs)
  refine At2.walkE hR hp hA (RC.cut hR hI (more := []) rfl ro2_mkCut hA.p.1 fun _ h ↦ nomatch h) W.wTag ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact .done _ (.inl ⟨_, tag_done P hTr W hA hm hc hpc⟩)
  · obtain ⟨hm, hc, hpc⟩ := hl
    obtain ⟨ph, hL⟩ := tag_loop P hTr W hA hm hc hpc
    exact loop _ 0 ph _ st1 rfl hL

end DC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
