module

public import ProverX64V3Clmul.Pool.FinishCall.FinLeft
public import ProverX64V3Clmul.Pool.FinishCall.PassWords
public import ProverX64V3Clmul.Pool.FinishCall.FinishRows

/-!
# Which bytes and blocks `finish` keeps from `RowSet::append`'s call to its end (x86-64)

- `chunk_passes`: a byte of an output's rows after both passes is as its own fixups leave it;
- `Here.off_at`, `Here.tot_at`: the offsets and the run's counts at the call;
- `LeftOff.sv_same`, `LeftOff.steps_same`: `steps`' header and block after the call;
- `LeftOff.out_old`, `Here.steps_old`: a block of the `RowSet` or of `steps` at the end that was live at `L567` is one that they had there.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live)
open ProverX64V3Clmul.Trace.Append.Body (Idle Foreign outBlk rowsE)
open ProverX64V3Clmul.Pool.Fixups (segFix_same)

public section

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 σ' σ : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d : DataMem} {hh : VecHdr} {pp b rs : BitVec 64} {m : MachineData} {D : List (BitVec 64 × Nat)}
  {W sb : BitVec 64 → Prop} {obl : Nat → List (BitVec 64 × Nat)}

/-! ## After both passes -/

/-- **A byte of an output's rows after both passes** is as the output's own fixups leave it. -/
theorem chunk_passes (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {tb : Tbl} {j c : Nat} (hj : j < F.L) (hc' : c < F.A.nc tb j)
    {q : BitVec 64} (hq : InRange (F.A.src tb j c) tb.cb q) : F.Firm q ∧ m2.get? q = (segFix F.fx j F.d).get? q := by
  have hB := o.obl_mem hj (o.chunk tb j hj c hc')
  have live : ∀ {b'}, b' ∈ F.A.Bs → b' ∈ F.σ.live := fun hb' ↦ h.blks.live _ (List.mem_append_right _ hb')
  have firm : F.Firm q := e.blk_firm h (List.mem_append_right _ hB) hq
  have other : ∀ k < F.L, k ≠ j → ¬ segReg F.fx k q := fun k hk hne hs ↦ by
    obtain ⟨t', c2, hc3, hin⟩ := seg_in h hx hk hs
    have := live_eq h.live (live (o.obl_mem hk (o.chunk t' k hk c2 hc3))) (live hB) (o.chunk_in h hk hc3 hin) hq
    exact o.obl_ne hk hj hne (o.chunk t' k hk c2 hc3) (this ▸ o.chunk tb j hj c hc')
  refine ⟨firm, ?_⟩
  obtain ⟨g0, g1⟩ := hF.not_fixG firm.toStill
  rw [hC.same _ (not_or.mpr ⟨g1, o.chunk_cnt e h hc hj hc' hq⟩)]
  by_cases hs : segReg F.fx j q
  · exact (hF.bytes _ g0).1 j hj hs
  · rw [segFix_same F.fx j F.d _ hs]
    refine (hF.bytes _ g0).2 fun k hk hs' ↦ ?_
    by_cases hkj : k = j
    · exact hs (hkj ▸ hs')
    · exact other k hk hkj hs'

section
variable (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m)
include H

/-- **An output's offset at the call.** -/
theorem Here.off_at (o : F.OutsHeap obl) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {j i : Nat} (hj : j < F.L) (hi : i < F.P) :
    WordAt m.dmem (F.A.op j + BitVec.ofNat 64 (4 * i)) 4 ((wordOf F.d (F.tot + BitVec.ofNat 64 (4 * i)) 4 +
      ((List.range j).map fun k ↦ wordOf F.d (F.A.op k + BitVec.ofNat 64 (4 * i)) 4).sum) % 2 ^ 32) := by
  refine (off_word o e H.pre hx hc hF hC hj hi).of_agree fun i' hi' ↦ ?_
  obtain ⟨n, hn, hle⟩ := e.cnts j hj (by omega)
  have h63 := (H.pre.app_pos (List.mem_append_right _ hn)).2
  dsimp only at h63
  refine H.firm2 (e.blk_firm H.pre (List.mem_append_right _ hn) ?_)
  rw [add_ofNat_add_ofNat]
  exact inRange_add (by dsimp only; omega) (by dsimp only; omega)

/-- **The run's count of a pc at the call.** -/
theorem Here.tot_at (o : F.OutsHeap obl) (e : F.FinEntry) (hx : F.FixPre sb) (hc : F.CntPre rs) (hF : F.FixOut rt σ1 l1 m1)
    (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {n : Nat} (hn : ∀ q, InRange F.tot n q → F.Firm q) (h64 : n < 2 ^ 64) (hle : 4 * F.P ≤ n) {i : Nat}
    (hi : i < F.P) : WordAt m.dmem (F.tot + BitVec.ofNat 64 (4 * i)) 4 ((wordOf F.d (F.tot + BitVec.ofNat 64 (4 * i)) 4 +
      ((List.range F.L).map fun k ↦ wordOf F.d (F.A.op k + BitVec.ofNat 64 (4 * i)) 4).sum) % 2 ^ 32) := by
  refine (tot_word o e H.pre hx hc hF hC hi).of_agree fun i' hi' ↦ H.firm2 (hn _ ?_)
  rw [add_ofNat_add_ofNat]
  exact inRange_add h64 (by omega)

/-! ## `steps` -/

/-- **`steps`' header is a byte that the call does not touch.** -/
theorem Here.sv_idle (e : F.FinEntry) {q : BitVec 64} (hq : InRange F.sv 24 q) : Idle F.Sap (F.callG m2 l2 σ' pp) m q := by
  have h := H.pre
  obtain ⟨hS, -, hs⟩ := h.steps.svOff q hq
  have old : F.Old q := ⟨hS.notRt, hs⟩
  exact
    { mapped := H.mapped old
      notOwn := H.not_own old
      notLive := H.not_live old (e.svLive q hq)
      notScr := fun h1 ↦ hS.stk (H.scr_stk h1)
      notHdr := fun tb h1 ↦ (h.rows_firm (tb.hdr_rows h.rows.sfNw h1)).1.sv hq
      notIt := hS.it
      notLate := fun hT h1 ↦ (hS.pool hT).2 (lateMem_same H.threads h1) }

/-- `steps`' header after the call. -/
theorem LeftOff.sv_same (e : F.FinEntry) (w : F.LeftOff rt l2 m2 σ' pp m D W σ l d) (hW : ∀ q, W q → FinishCall.stk F.R F.S q) {q : BitVec 64}
    (hq : InRange F.sv 24 q) : d.get? q = m.dmem.get? q :=
  (w.idle q (H.sv_idle e hq)).1 fun h ↦ (H.pre.steps.svOff q hq).1.stk (hW q h)

/-- **`steps`' block after the call**: live, its bytes the same. -/
theorem LeftOff.steps_same (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) (o : F.OutsHeap obl) (e : F.FinEntry)
    (w : F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b F.L) W σ l d) {b0 : BitVec 64 × Nat} (hb : b0 ∈ hh.block 200) :
    b0 ∈ σ.live ∧ ∀ q, InRange b0.1 b0.2 q → d.get? q = m.dmem.get? q :=
  w.foreign b0 (H.steps_foreign hb) (H.steps_dropped hF hC o e hb le_rfl)

/-! ## Where the blocks at the end come from -/

/-- **`steps`' block at the end, if it was live at `L567`,** is the one that it had. -/
theorem Here.steps_old (hL : F.SameLines l2) {b0 : BitVec 64 × Nat} (hb : b0 ∈ hh.block 200) (h0 : b0 ∈ F.σ.live) : b0 ∈ F.h0.block 200 := by
  refine Classical.byContradiction fun hs ↦ ?_
  have hpos := (H.pre.live.2.2 b0 h0).2.2.2.2.1
  have hq : ∀ q, InRange b0.1 b0.2 q → ((F.C σ2 m2).at d1).Born q := fun q hq ↦ H.cm.sm.born q ⟨b0, hb, hq⟩
  refine H.not_born (H.pre.blk_old h0 (fun i hi e ↦ H.born_line hpos hq hi (by rw [hL i hi]; exact e.symm)) hs (inRange_first hpos))
    (hq _ (inRange_first hpos))

/-- **A block of the `RowSet` at the end, if it was live at `L567`,** is one that the `RowSet` or `steps` had. -/
theorem LeftOff.out_old (hL : F.SameLines l2)
    (w : F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b F.L) W σ l d) (hW : ∀ q, W q → FinishCall.stk F.R F.S q) {t : Tbl} {hc : VecHdr}
    {cp : Nat → BitVec 64} (f : Trace.Append.Body.TabFin t 6 (F.callG m2 l2 σ' pp) m σ d hc cp) {b0 : BitVec 64 × Nat}
    (hb : b0 ∈ outBlk t (F.callG m2 l2 σ' pp) hc cp) (h0 : b0 ∈ F.σ.live) : b0 ∈ F.A.sfBlks ++ F.h0.block 200 := by
  refine Classical.byContradiction fun hn ↦ (f.other b0 hb).1 ?_
  rw [List.mem_append, not_or] at hn
  have hpos := (H.pre.live.2.2 b0 h0).2.2.2.2.1
  refine
    { live := ?_
      notSf := hn.1
      pool := fun hT q hq ↦ ?_
      line := fun hT i hi hp e ↦ ?_ }
  · by_cases hl : ∀ i < F.T, b0 ≠ lineBlock (F.lines i)
    · exact H.blk_live h0 hl hn.2
    · simp only [Classical.not_forall, Decidable.not_not] at hl
      obtain ⟨i, hi, e⟩ := hl
      rw [← hL i hi] at e
      rw [e] at hpos ⊢
      exact H.line_live hi (Nat.pos_of_mul_pos_left hpos)
  · have E := H.entry hT .xor
    have key : ¬ PoolBytes σ' F.T F.p F.wp F.cell F.tbs m.dmem q := fun h1 ↦ by
      obtain ⟨-, h2, -, h4⟩ := E.shared.2.2.2.1 q h1
      have hm := E.poolBytes_mapped hT h1
      have hl : Loose σ' F.T l2 (F.callG m2 l2 σ' pp).regs m.dmem q := f.loose hT b0 hb q hq
      rcases hl with (h3 | h3 | ⟨i, hi, h3⟩) | ⟨r, hr, hin⟩
      · exact h2 h3
      · rw [Option.isNone_iff_eq_none.mp h3] at hm
        exact absurd hm (by simp)
      · obtain ⟨r, hr, hin⟩ := inScratch_regions (sc := ⟨F.tbs, F.off, l2⟩) hi (.inr h3)
        exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
      · exact h4 ⟨r, List.mem_append_right _ hr, hin⟩
    refine ⟨fun h1 ↦ key (.inl (.inl h1)), fun h1 ↦ key ?_⟩
    rcases h1 with h1 | ⟨i, -, hi, h1⟩
    · exact .inr (.inr ⟨hT, h1⟩)
    · exact .inr (.inl ⟨i, hi, .inr h1⟩)
  · have hs := w.sameLines H hW hL hT i hi
    have e : lineBlock (l2 i) = b0 := e
    refine f.lines hT l (w.pool hT).tls b0 hb i hi ?_ ?_
    · rw [hs, ← hL i hi]
      exact hp
    · rw [hs, ← hL i hi]
      exact e

end

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.chunk_passes
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.off_at
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.tot_at
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.steps_same
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Here.steps_old
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.LeftOff.out_old
