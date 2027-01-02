module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverX64V3Clmul.Pool.SegRun.Dispatch
public import ProverAsm.Runtime.ClaimOnce
public import ProverX64V3Clmul.Hints.TableCell

/-!
# The segments' dispatch, for claims that allocate, keep blocks and share an `Once` cell

`cell_runs`: the job's premise of `seg_dispatch` (`JobRuns`), from the pool's one contract and the confined walk of a claim (`ClaimRunOnce`), to the end `CellOut`:
what the claims left, and the cell as it was or built. The entry says nothing of the value: the word is `3` or `0` (`OnceUse.entry`).
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Pool.FinishCall

@[expose] public section

/-- **The segments' job with the cell**: the cell's bytes count as written by each claim, as any of them may build the value. -/
abbrev cellJob (n : Nat) (J Rd Wr : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (O : OnceCell) : PassJob :=
  segJob n J Rd Wr fun c q ↦ W c q ∨ O.A q

/-- **What the segments' dispatch leaves**, from a view `m` of `drain`'s call to the memory `d` at the end of the wait, the runtime at `σ'`, the scratches' lines
`l'`: a tiling `cs` of the tasks; for each claim its fact `Q` of the blocks `gs c` that it kept, which are live, in no scratch, no other claim's and none of the value's; the new live
blocks are those, the value's and the lines; the lines are the same as at the start; and the cell: as in `m`, with the word INCOMPLETE; or built with the blocks `hs`, in `m` already or by one of the
claims, whose blocks are then live and none of the `gs`. -/
def CellOut [Host] (F : SiteG) (n : Nat) (O : OnceCell) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (m : MachineData) (d : DataMem)
    (σ' : RtState) (l' : Nat → BitVec 64 × Nat) : Prop :=
  ∃ (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) (new : List (BitVec 64 × Nat)), Tiles F.T 0 n cs ∧ (∀ c ∈ cs, Q c (gs c) d) ∧
    (∀ b, (∃ c ∈ cs, b ∈ gs c) ∨ b ∈ new → b ∈ σ'.live ∧ (∀ w < F.T, b ∉ lineTok (l' w)) ∧ (b ∉ F.σ.live ∨ ∃ w < F.T, b ∈ lineTok (F.lines w))) ∧
    (∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ∀ b ∈ gs c, b ∉ gs c') ∧ (∀ c ∈ cs, ∀ b ∈ gs c, b ∉ new) ∧
    NewLiveIn F.σ σ' F.T F.lines l' (cs.flatMap gs ++ new) ∧
    HoleKept m { m with dmem := d } ∧ (∀ w < F.T, l' w = F.lines w) ∧
    ((new = [] ∧ (WordAt m.dmem O.a 4 3 ∧ WordAt d O.a 4 3 ∧ (∀ q, O.V q → d.get? q = m.dmem.get? q) ∨ ∃ hs, O.Built hs d ∧ O.Built hs m.dmem)) ∨
      WordAt m.dmem O.a 4 3 ∧ O.Built new d)

end

public section

variable [Host] {F : SiteG} {rt : Runtime} {n N0 : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop} {O : OnceCell}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat} {e : DataMem}

/-- The hole is unmapped in the pass's memories too. -/
theorem near_hole (h : F.PassCtx rt) {d : DataMem} (hd : F.Near d) (hh : HoleUnmapped F.d) : HoleUnmapped d := fun q hq ↦ by
  by_cases hn : F.NearW q
  · have := hh q hq
    rw [← Option.not_isSome, (h.near_off hn).1] at this
    cases this
  · rw [hd.same q hn]; exact hh q hq

/-- **What the end of a dispatch of the segments' job says**: from the claims' end (`CellReal`) to `CellOut`, or a claim's stop. -/
theorem cell_end (hj : F.JobPreWide (cellJob n J Rd Wr W O)) {stop : MachineState → Prop} {own : Prop → MachineState → Prop} (hC : CauseStops own stop) {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
    (P : F.Pub (cellJob n J Rd Wr W O) 16 e m.dmem) (hrdi : reg m .rdi = F.p) (hA : DispatchAt rt F.Sd F.T F.tbs F.off (F.jobOf (cellJob n J Rd Wr W O)) F.cell F.σ F.lines F.wp o m slot priv out J₀ I stop) {st : MachineState}
    (h1 : DrainStop (fun short st ↦ own short st ∨ stop st) st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, CellReal (dispOf rt F.Sd F.T F.tbs F.off (F.jobOf (cellJob n J Rd Wr W O)) F.cell F.σ F.lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False O W Q γ st.data.dmem) :
    stop st ∨ st.pc = out ∧ I st ∧ (∃ i, Waited (reg m .rdi) i st.data.dmem) ∧
      (∃ σ' l', F.JobStep rt (cellJob n J Rd Wr W O) m st.data.dmem σ' l' ∧ CellOut F n O Q m st.data.dmem σ' l') ∧ Woken F.T F.wp F.σ.thr m.dmem st.data.dmem := by
  have ewp := there_wp hA.there
  refine h1.imp hC.drain fun ⟨hpc, hI, hw, γ, g, cs, ht, hcs, hnw3, hg, ⟨cs', gs, l', h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩, hwk⟩ ↦ ?_
  obtain rfl := h1.eq_of_subset ht fun c hc ↦ (h2 c hc).1.2
  refine ⟨hpc, hI, hw, ⟨γ.rt, l', ⟨h5, h8, fun q q1 q2 q3 q4 q5 ↦ ?_, ewp ▸ hwk.2⟩, ?_⟩, ?_⟩
  · rw [← hrdi] at q2
    by_cases hc : ∃ w < F.T, InRange (scratchCell (F.tbs w) F.off) scratchCellBytes q
    · obtain ⟨w, hw, hq⟩ := hc
      exact (h4 id).2 w hw q hq
    refine h10 q ?_
    rintro ((q' | q' | q' | q') | q' | q' | ⟨c, hc, q'⟩)
    · exact q1 (BarFix.toRet q')
    · exact q2 (.inl q')
    · exact q2 (.inr q')
    · exact q3 (ewp ▸ q')
    · exact q4 (P.near.rtMem q')
    · exact hc q'
    · rcases q' with q' | ⟨-, q'⟩
      · exact q5 (hj.wr c q (.inl q'))
      · exact q5 (hj.wr c q (.inr q'))
  · -- The claims' own blocks, and those of the value.
    have plain : (∀ c ∈ cs', g.kept c = []) → ((WordAt m.dmem O.a 4 3 ∧ WordAt st.data.dmem O.a 4 3 ∧ (∀ q, O.V q → st.data.dmem.get? q = m.dmem.get? q)) ∨
        ∃ hs, O.Built hs st.data.dmem ∧ O.Built hs m.dmem) → CellOut F n O Q m st.data.dmem γ.rt l' := fun hk hc ↦
      ⟨cs', gs, [], h1, fun c hc ↦ by
          obtain ⟨⟨⟨bs', e, -, hq⟩, -⟩, -⟩ := h2 c hc
          rw [hk c hc, List.append_nil] at e
          exact e ▸ hq, fun b hb ↦ hb.elim (fun ⟨c, hc, hb⟩ ↦ (h2 c hc).2 b hb) fun hb ↦ (nomatch hb), h3, fun _ _ _ _ ↦ List.not_mem_nil, by rw [List.append_nil]; exact h6, h7, (h4 id).1, .inl ⟨rfl, hc⟩⟩
    cases g with
    | cold => exact plain (fun _ _ ↦ rfl) (.inl ⟨hnw3 fun _ e ↦ (nomatch e), hg⟩)
    | run c => exact hg.elim
    | built o hs =>
      cases o with
      | none => exact plain (fun _ _ ↦ rfl) (.inr ⟨hs, hg⟩)
      | some c0 =>
        have hc0 : c0 ∈ cs' := hcs c0 rfl
        have hk : ∀ c, c ≠ c0 → (OncePh.built (some c0) hs).kept c = [] := fun c hne ↦ by simp [OncePh.kept, Ne.symm hne]
        obtain ⟨⟨⟨bs', e0, hn0, hq0⟩, -⟩, hb0⟩ := h2 c0 hc0
        rw [OncePh.kept_self] at e0 hn0
        have sub : ∀ c, ∀ b ∈ (if c = c0 then bs' else gs c), b ∈ gs c := fun c b hb ↦ by
          by_cases e : c = c0
          · subst e; rw [ite_eq_left rfl] at hb; rw [e0]; exact List.mem_append_left _ hb
          · rwa [ite_eq_right e] at hb
        refine ⟨cs', fun c ↦ if c = c0 then bs' else gs c, hs, h1, fun c hc ↦ ?_, fun b hb ↦ ?_, fun c hc c' hc' hne b hb hb' ↦
          h3 c hc c' hc' hne b (sub c b hb) (sub c' b hb'), fun c hc b hb h' ↦ ?_, fun b hb hn ↦ (h6 b hb hn).imp_left fun hb ↦ ?_, h7, (h4 id).1, .inr ⟨hnw3 fun _ e ↦ (nomatch e), hg.1⟩⟩
        · by_cases e : c = c0
          · subst e; simp only; exact hq0
          · obtain ⟨⟨⟨bs, e', -, hq⟩, -⟩, -⟩ := h2 c hc
            rw [hk c e, List.append_nil] at e'
            simp only [ite_eq_right e]
            exact e' ▸ hq
        · rcases hb with ⟨c, hc, hb⟩ | hb
          · exact (h2 c hc).2 b (sub c b hb)
          · exact hb0 b (by rw [e0]; exact List.mem_append_right _ hb)
        · by_cases e : c = c0
          · subst e; simp only [ite_true] at hb; exact hn0 b hb h'
          · simp only [ite_eq_right e] at hb
            exact h3 c hc c0 hc0 e b hb (by rw [e0]; exact List.mem_append_right _ h')
        · obtain ⟨c, hc, hb⟩ := List.mem_flatMap.1 hb
          by_cases e : c = c0
          · subst e
            rw [e0] at hb
            exact (List.mem_append.1 hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, by simp only; exact hb⟩))
              (List.mem_append_right _)
          · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, by simp only [ite_eq_right e]; exact hb⟩)
  · exact ewp ▸ hwk.1

/-- **The segments' job runs** (see the module's docstring). `hn0`: there is a segment. `hhu`: no byte of the hole is data memory. `hew`: the GOT slot of
`__errno_location` does not wrap around. `hrun`: each claim's confined walk, and what the job shows of its bytes and of the cell, at each memory with the job
published. -/
theorem cell_runs (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h : F.PassCtx rt) (hj : F.JobPreWide (cellJob n J Rd Wr W O)) (hn0 : 0 < n) (hT : 2 ≤ F.T)
    (hhu : HoleUnmapped F.d) (hew : NoWrap (gotAddr "__errno_location") 8) {ids : Prop} (hnw : ids → ∀ w < F.T, NoWrap (F.tbs w + addrOf workerIdDtpoffLabel) 8)
    {stop : MachineState → Prop} {own : Prop → MachineState → Prop} (hC : CauseStops own stop) (hrun : ∀ m : MachineData, F.Pub (cellJob n J Rd Wr W O) 16 e m.dmem → rspOf m = F.R - 8#64 → reg m .rdi = F.p →
      (∀ short : Prop, ∃ N, @ClaimRunOnce (Host.because short) O rt F.Sd F.T F.tbs ids (F.jobOf (cellJob n J Rd Wr W O)) F.cell J (fun _ ↦ Rd) W Q N (fun st ↦ own short st ∨ stop st) m.dmem) ∧
        OnceUse F.T n J O (fun _ ↦ Rd) W Q m.dmem) :
    F.JobRunsIn rt (cellJob n J Rd Wr W O) 16 e (CellOut F n O Q) stop := fun {o m slot priv out J₀ I} P hrsp hrdi hA hJ ↦ by
  obtain ⟨hwalk, hU⟩ := hrun m P hrsp hrdi
  have hc0 : ClaimOf F.T n ⟨0, 1, 0⟩ := ⟨Nat.zero_lt_one, hn0, by show 0 < F.T; omega⟩
  have key := ClaimRunOnce.dispatch hd hA (hC.ok hA.stops) (fun short ↦ (hwalk short).choose_spec) hU (fun stk mem ↦ ⟨(hJ stk mem).mapped, (hJ stk mem).off, (hJ stk mem).reads, fun c q hc hq ↦
    (hJ stk mem).writes c q hc (.inl hq)⟩) (fun stk mem q hq ↦ ((hJ stk mem).writes _ q hc0 (.inr hq)).2) (near_hole h P.near hhu) hew hnw
  exact key.mono fun st h1 ↦ cell_end hj hC P hrdi hA h1

/-! ## `TABLE` -/

open ProverX64V3Clmul.Hints (tableCell tableCellZ DlogTableAt GPowHdr TableStep tableNew tableLabel tableBytes tableCell_word tableCell_noWrap tableCell_align tableCell_read
  tableCell_built tableCell_named tableCell_table) in
/-- **`TABLE` at the segments' dispatch, built or not**: `OnceUse` for the claims' bytes `R`, `W` and the entry `tb`. `hal` is the static's alignment; `Z` the
job's bytes that no block of the claims has. -/
theorem table_use {T : Nat} {Z : BitVec 64 → Prop} {R : Claim → BitVec 64 → Prop} {d : DataMem} {σ : RtState} {tb : Option GPowHdr} (ht : DlogTableAt σ d tb)
    (hal : (addrOf tableLabel).toNat % 8 = 0)
    (apart : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (frame : ∀ c bs d d', ClaimOf T n c → Q c bs d → (∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) → Q c bs d')
    (cell : ∀ q, tableCell.A q → J q) (off : ∀ c q, ClaimOf T n c → R c q ∨ W c q → ¬ tableCell.A q)
    (blocks : ∀ h, tb = some h → ∀ q, InWords (h.blocks ProverAsm.Model.Hints.babyTable) q → J q ∧ ∀ c, ClaimOf T n c → ¬ W c q ∧ ¬ R c q)
    (other : ∀ q, Z q → J q ∧ ∀ h, tb = some h → ¬ InWords (h.blocks ProverAsm.Model.Hints.babyTable) q)
    (hgot : GotSlots σ d) (hl : LiveApart σ d) :
    OnceUse T n J (tableCellZ Z) R W Q d where
  apart := apart
  frame := frame
  cell := cell
  off := off
  word := tableCell_word
  noWrap := tableCell_noWrap ht.2.1
  align := tableCell_align hal
  read := tableCell_read
  entry := by
    cases tb with
    | none => exact .inl ht.2.2.2.2
    | some h =>
      have hb := tableCell_built ht hl
      refine .inr ⟨hb.2.1 ▸ hb, fun q hq ↦ ?_⟩
      rw [hb.2.1] at hq
      obtain ⟨b, hm, hin⟩ := id hq
      exact ⟨(blocks h rfl q hq).1, fun l hl i hi (h' : InRange q 1 (gotAddr l + BitVec.ofNat 64 i)) ↦ hgot.2.1 b (ht.2.2.2.2.2.2.2.1 b hm).1 l hl i hi (by rw [BarFix.one h']; exact hin), (blocks h rfl q hq).2⟩
  other q hq := (other q hq).1
  valueOff h q hq hz := by
    cases tb with
    | none =>
      have h3 : WordAt d tableCell.a 4 3 := ht.2.2.2.2
      have := h3.2.symm.trans h.1.2
      omega
    | some x => exact (other q hz).2 x rfl ((tableCell_named ht).2 ▸ (show InWords (tableCell.H d) q from hq))

open ProverX64V3Clmul.Hints (tableCell DlogTableAt GPowHdr TableStep tableNew tableLabel tableBytes tableCell_built tableCell_named tableCell_table) in
/-- **`TABLE` after the segments' dispatch**, from the cell's end: the contracts' `DlogTableAt`, a table that was built is the same one (`TableStep`), and the
value's new blocks are the new table's (`tableNew`). `hkeep`: the blocks of a table that was built stay live. -/
theorem table_out {σ σ' : RtState} {m : MachineData} {d : DataMem} {tb : Option GPowHdr} {new : List (BitVec 64 × Nat)} (ht : DlogTableAt σ m.dmem tb)
    (hc : (new = [] ∧ (WordAt m.dmem tableCell.a 4 3 ∧ WordAt d tableCell.a 4 3 ∧ (∀ q, tableCell.V q → d.get? q = m.dmem.get? q) ∨
      ∃ hs, tableCell.Built hs d ∧ tableCell.Built hs m.dmem)) ∨ WordAt m.dmem tableCell.a 4 3 ∧ tableCell.Built new d)
    (hl : LiveApart σ' d) (hnew : ∀ b ∈ new, b ∈ σ'.live) (hkeep : ∀ h, tb = some h → ∀ b ∈ h.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ'.live)
    (hm : Mapped d (addrOf tableLabel) tableBytes) (ho : ProverAsm.Statement.TranscriptTier.NotOwned σ' [(addrOf tableLabel, tableBytes)]) :
    ∃ tb', DlogTableAt σ' d tb' ∧ TableStep tb tb' ∧ new = tableNew tb tb' := by
  have hnw := ht.2.1
  have hgot := ht.2.2.2.1
  have clash : ∀ {e : DataMem} {a : BitVec 64}, WordAt e a 4 3 → WordAt e a 4 0 → False := fun h h' ↦ by
    have := h.2.symm.trans h'.2
    omega
  cases tb with
  | none =>
    have h3 : WordAt m.dmem tableCell.a 4 3 := ht.2.2.2.2
    rcases hc with ⟨rfl, ⟨-, h, -⟩ | ⟨hs, -, h⟩⟩ | ⟨-, h⟩
    · exact ⟨none, ⟨hm, hnw, ho, hgot, h⟩, fun h ↦ (nomatch h), rfl⟩
    · exact (clash h3 h.1).elim
    · obtain ⟨e, h1⟩ := tableCell_table h hl hnew hm hnw ho hgot
      exact ⟨_, h1, fun h ↦ (nomatch h), e⟩
  | some h0 =>
    have hb := tableCell_named ht
    rcases hc with ⟨rfl, ⟨h, -⟩ | ⟨hs, h, h'⟩⟩ | ⟨h, -⟩
    · exact (clash h hb.1).elim
    · obtain rfl : h0.blocks ProverAsm.Model.Hints.babyTable = hs := hb.2.symm.trans h'.2.1
      obtain ⟨e, h1⟩ := tableCell_table h hl (hkeep h0 rfl) hm hnw ho hgot
      rw [← ProverX64V3Clmul.Hints.GPowHdr.blocks_inj e] at h1
      exact ⟨some h0, h1, fun _ ↦ rfl, rfl⟩
    · exact (clash h hb.1).elim

#guard_axioms cell_runs
#guard_axioms table_use
#guard_axioms table_out

end

end ProverX64V3Clmul.Pool.SegRun
