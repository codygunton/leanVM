module

public import ProverX64V3Clmul.Ntt.Deep.IpKit
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: where the bytes are, and what stays

- `IpAt.stk`, `IpAt.got_slot`, `IpAt.shared`: the claims' stacks, the GOT slots of the sink's code, and the bytes that
  every claim reads.
- `IpAt.mine`, `IpAt.mine_apart`: a worker's cell and the blocks in its hands (`Mine`).
- `ip_byte`, `job_shared`, `job_mine`: the sink's bytes are none of these.
- `IpGlob.view_move`: what holds between two moves survives a change of the bytes that each worker has for itself.
- `IpBd.move`, `IpFrm.move`, `Rested.move`: a claim that waits keeps its state when its own bytes stay.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.HandOver (HoSinkRep)
open ProverX64V3Clmul.Ntt.GatheredRun (Bare scratchF_congr lines_words)

set_option Elab.async false

public section

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {Q : DataMem × (Claim → Loc) → Prop} {c c' : Claim} {m0 m1 : MachineData} {i e : Nat} {γ γ' : Ghost}
  {M M' : DataMem} {s : DataMem × (Claim → Loc)} {q : BitVec 64}

omit [Host] in
theorem not_none {a : Option UInt8} (h : a.isSome) : ¬ a.isNone := fun h' => not_isSome h' h

/-! ## The bytes -/

theorem IpAt.stk (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) {w : Nat} (hw : w < D.T) (hq : D.Stk w q) :
    ¬ D.Fixed q ∧ Plain D M γ q := by
  have hs : D.Stacks q := .inl ⟨w, hw, hq⟩
  have hl : D.Local q := .inl hs
  obtain ⟨h1, h2, h3, h4⟩ := g.pool.plain (o.entryOk.loc_src hl) (o.entryOk.loc q hl).2
  exact ⟨fun h => (o.entryOk.fix q h).1 hs, h1, h2, h3, fun h => (o.entryOk.bar q h).1 hs, h4⟩

theorem IpAt.got_slot (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) (hq : SinkGot q) :
    ¬ D.Local q ∧ D.Fixed q ∧ Plain D M γ q := by
  obtain ⟨l, hl, hin⟩ := hq
  have hs : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
  have hn : ¬ GotApart q 1 := fun h => h l hs.1 _ hin (by
    rw [BarFix.at_off]
    exact BarFix.self q)
  have hf : D.Fixed q := .inr (.inr (.inr (.inr (.inr (.inl hn)))))
  have hm : (D.mem.get? q).isSome := LocalJob.mapped_at (o.entryOk.rt.2.2.1 l hs.1).1.1 hin
  obtain ⟨h1, h2, h3, h4⟩ := g.pool.plain (fun h => (o.entryOk.fix q hf).2.1 (src_iff.1 h)) hm
  exact ⟨fun h => hn (o.entryOk.loc q h).1.2.1, hf, h1, h2, h3, o.bar.got l hs.1 hs.2 q hin, h4⟩

/-- **A byte that every claim reads.** -/
theorem IpAt.shared (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) (hq : x.R q) :
    Plain D M γ q ∧ ¬ D.Local q ∧ ¬ P.j.Fresh q := by
  obtain ⟨h1, h2, h3, h4, -⟩ := o.rs q hq
  obtain ⟨a1, a2, a3, a4⟩ := g.pool.plain h3 h2
  exact ⟨⟨a1, a2, a3, h4, a4⟩, h1, o.fresh q hq⟩

/-- **A worker's cell and the blocks in its hands.** -/
theorem IpAt.mine (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) (hG : GhostOk D.rt D.T γ M)
    (hw : c.worker < D.T) (hq : Mine D c (γ.tok c.worker) q) : (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧
      ¬ D.Barred q ∧ ¬ D.Fixed q ∧ ¬ D.Local q := by
  have E := o.entryOk
  rcases hq with hq | ⟨b, hb, hq⟩
  · obtain ⟨a1, a2, a3, -⟩ := g.pool.plain (E.cell_src hw hq) (E.cell_mapped hw hq)
    exact ⟨a1, a2, a3, fun h => (E.bar q h).2.2.2 _ hw hq, fun h => (E.fix q h).2.2 _ hw hq, E.cell_loc hw hq⟩
  · obtain ⟨a1, a2, a3⟩ := SlotJob.live_plain hG (hG.2.1 _ hw b hb) hq
    have hs := g.pool.tok _ hw q ⟨b, hb, hq⟩
    exact ⟨a1, a2, a3, fun h => (E.bar q h).2.2.1 (src_iff.1 hs), fun h => (E.fix q h).2.1 (src_iff.1 hs),
      fun h => E.loc_src h hs⟩

/-- Two workers have different ones. -/
theorem IpAt.mine_apart (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) (hG : GhostOk D.rt D.T γ M)
    (hw : c.worker < D.T) (hw' : c'.worker < D.T) (hne : c.worker ≠ c'.worker) (hq : Mine D c (γ.tok c.worker) q) :
    ¬ Mine D c' (γ.tok c'.worker) q := by
  have E := o.entryOk
  rintro (hq' | hq')
  · rcases hq with hq | hq
    · exact E.cell_apart hw hw' hne hq hq'
    · exact E.cell_src hw' hq' (g.pool.tok _ hw q hq)
  · rcases hq with hq | ⟨b, hb, hq⟩
    · exact E.cell_src hw hq (g.pool.tok _ hw' q hq')
    · obtain ⟨b', hb', hq'⟩ := hq'
      have e := live_eq hG (hG.2.1 _ hw b hb) (hG.2.1 _ hw' b' hb') hq hq'
      subst e
      exact hG.2.2.1 _ hw _ hw' hne b hb hb'

/-- Where the job's bytes are in a state of the dispatch. -/
theorem ip_byte (J : JobPlace D P) (o : IpAt D x k ka kf kr N0 P Bad) (r : HoSinkRep D P)
    (hR : poolRep D P (ipTramp D x k ka kf P) Q M γ s) (hq : JobByte P.J P.H M q) : (¬ D.Local q ∧ Plain D M γ q) ∧
      (∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧ ((P.J q → ¬ P.Ro q) → ¬ D.Fixed q) :=
  J.byte o.entryOk (show IpGlob D x P M γ from hR.2.2.2).pool (r.ghost _ _ _ hR.1) (r.heap M γ s hR.1) hR.2.1 hq

theorem job_shared (o : IpAt D x k ka kf kr N0 P Bad) (r : HoSinkRep D P) (hR : P.Rep M γ s) (hq : x.R q) :
    ¬ JobByte P.J P.H M q := by
  rintro (h | ⟨b, hb, hin⟩)
  · exact (o.rs q hq).2.2.2.2.2 h
  · exact (r.heap M γ s hR b hb).elim (fun hb => o.heap b hb q hin hq) fun hf => o.fresh q hq (hf q hin)

theorem job_mine (J : JobPlace D P) (o : IpAt D x k ka kf kr N0 P Bad) (r : HoSinkRep D P)
    (hR : poolRep D P (ipTramp D x k ka kf P) Q M γ s) (hw : c.worker < D.T) (hq : Mine D c (γ.tok c.worker) q) :
    ¬ JobByte P.J P.H M q := fun h => by
  obtain ⟨⟨-, -, -, -, -, h1⟩, h2, -⟩ := ip_byte J o r hR h
  exact hq.elim (h2 _ hw) (h1 _ hw)

omit [Host] in
/-- The footprint of a claim's own code. -/
theorem wr_own (hq : jWr D True (fun _ _ => False) c m0 γ q) :
    scratchRet m0 D.S q ∨ Mine D c (γ.tok c.worker) q := jWr_own hq

/-! ## What stays between two moves -/

/-- **A change of the bytes that each worker has for itself.** -/
theorem IpGlob.view_move (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) (hG : GhostOk D.rt D.T γ M)
    (hl : ∀ q, ¬ D.Local q → M'.get? q = M.get? q) (he : ∀ q, (M'.get? q).isSome = (M.get? q).isSome) :
    IpGlob D x P M' γ ∧ GhostOk D.rt D.T γ M' ∧ ∀ w < D.T, AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ M' w := by
  have E := o.entryOk
  have hk : Kept M M' := fun q hq => by rw [he]; exact hq
  have hG' : GhostOk D.rt D.T γ M' := LocalJob.ghostOk_congr hG
    (fun q hq => hl q fun h => E.loc_src h (g.pool.since.own q hq)) hk
    fun l h j hj => hl _ fun h' => (E.loc _ h').1.2.1 l h j hj (BarFix.self _)
  refine ⟨⟨fun q hq => (hl q (o.rs q hq).1).trans (g.words q hq), fun q hq => hk q (g.loc q hq), g.pool.view he,
    fun q hq => (hl q fun h => hq (.inl h)).trans (g.same q hq)⟩, hG', fun w hw ⟨line, h1, h2⟩ => ?_⟩
  exact ⟨line, LocalJob.scratchAt_congr h1 (fun q hq => hl q (E.cell_loc hw hq))
    (LocalJob.mapped_line (γ := γ) (w := w) h2 fun b hb => (hG'.1.2.1.2.2 b (hG'.2.1 w hw b hb)).1), h2⟩

end

/-! ## A claim that waits -/

section
variable [Host] {D : Disp} {x : IpArgs} {k ka kf : Nat} {c : Claim} {m0 m1 : MachineData} {i e : Nat}
  {tk : List (BitVec 64 × Nat)} {d d' : DataMem} {st : MachineState}

omit [Host] in
/-- The worker's scratch at rest. -/
theorem Rested.move (h : Rested D c tk d) (hs : ∀ q, Mine D c tk q → d'.get? q = d.get? q) : Rested D c tk d' := by
  obtain ⟨line, h1, h2⟩ := h
  refine ⟨line, LocalJob.scratchAt_congr h1 (fun q hq => hs q (.inl hq)) fun j hj => ?_, h2⟩
  rw [hs _ (.inr (lines_words h2 (ProverAsm.Runtime.inRange_ofLt hj)))]
  exact h1.2.2.2.2.2.2.2.1 j hj

omit [Host] in
/-- The borrowed scratch, its lines in the worker's hands. -/
theorem scr_move {line : BitVec 64 × Nat} {len : Nat} (h : ScratchF d (cellOf D c) line (2 ^ 64 - 1) len)
    (ht : ∀ b ∈ lineTok line, b ∈ tk) (hs : ∀ q, Mine D c tk q → d'.get? q = d.get? q) :
    ScratchF d' (cellOf D c) line (2 ^ 64 - 1) len :=
  scratchF_congr h (fun q hq => hs q (.inl hq)) fun j hj => by
    obtain ⟨b, hb, hin⟩ := lines_words (tk := lineTok line) rfl (ProverAsm.Runtime.inRange_ofLt hj)
    rw [hs _ (.inr ⟨b, ht b hb, hin⟩)]
    exact h.2.2.2.2.2.2.2.1 j hj

/-- **A claim at its own segment keeps its state** when its stack, its worker's cell and the blocks in its worker's
hands stay. -/
theorem IpBd.move (h : IpBd k ka kf D x i c m0 e tk st) (hN : 288 ≤ D.S)
    (hs : ∀ q, scratchRet m0 D.S q → d'.get? q = st.data.dmem.get? q)
    (hm : ∀ q, Mine D c tk q → d'.get? q = st.data.dmem.get? q) :
    IpBd k ka kf D x i c m0 e tk ⟨{ st.data with dmem := d' }, st.pc⟩ := by
  obtain ⟨hp, hlo, hdf, h⟩ := h
  have h0 := hp.stack
  have hfr : ∀ o < 168, d'.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o ho =>
    hs _ (fr_stk h0 (by omega) ho)
  have hgb : ∀ o < 296, d'.get? (gbase m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (gbase m0 + BitVec.ofNat 64 o) :=
    fun o ho => hs _ (by
      have e : gbase m0 = rspOf m0 - BitVec.ofNat 64 288 := by
        unfold gbase
        rw [fr_zero]
        bv_omega
      rw [e]
      exact dn_stk h0 hN ho)
  have frame : ∀ {ws : List (Nat × BitVec 64)}, Frame ws m0 st.data.dmem →
      (∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + 8 ≤ 160 ∧ (w.1 + 8 ≤ 16 ∨ 24 ≤ w.1)) → Frame ws m0 d' := fun h hw =>
    h.move hw fun o _ ho _ => hfr o ho
  have w8 : ∀ {a : BitVec 64} {v : BitVec 64} {o : Nat}, a = gbase m0 + BitVec.ofNat 64 o → o + 8 ≤ 296 →
      ReservePcsSeg.W8 st.data.dmem a v → ReservePcsSeg.W8 d' a v := fun {a v o} e ho h => by
    subst e
    refine h.move fun j hj => ?_
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hgb _ (by omega)
  have word : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt st.data.dmem (fr m0 o) 8 v → WordAt d' (fr m0 o) 8 v :=
    fun ho h => h.of_agree fun j hj => by
      rw [fr_add]
      exact hfr _ (by omega)
  have grows : ∀ {len : Nat}, Grows x m0 (cellOf D c) len st.data.dmem → Grows x m0 (cellOf D c) len d' := fun h =>
    ⟨frame h.frame fun _ hw => bodyW_at hw, word (by decide) h.add⟩
  have mid : ∀ {line : BitVec 64 × Nat} {sv : Reg64 → BitVec 64} {nc a b : BitVec 64},
      ReservePcsSeg.Mid (resOf k m0 (cellOf D c) line sv) ka nc a b st.data →
      ReservePcsSeg.Mid (resOf k m0 (cellOf D c) line sv) ka nc a b { st.data with dmem := d' } := fun h =>
    h.move (fun _ _ => rfl) h.df fun o _ h2 => hgb o (by omega)
  have ready : ∀ {line : BitVec 64 × Nat} {len : Nat}, tk = lineTok line → Ready k x m0 i (cellOf D c) line len st →
      Ready k x m0 i (cellOf D c) line len ⟨{ st.data with dmem := d' }, st.pc⟩ := fun ht R =>
    ⟨R.rsp, R.df, frame R.frame fun _ hw => bodyW_at hw, scr_move R.scr (fun b hb => by rw [ht]; exact hb) hm,
      ⟨R.task.r13, R.task.rbp, R.task.r14, R.task.r15⟩, R.place.imp id fun ⟨h1, h2⟩ =>
        ⟨h1.imp (fun ⟨h3, h4⟩ => ⟨h3, word (by decide) h4⟩) id, h2⟩⟩
  refine ⟨hp, hlo, hdf, ?_⟩
  rcases e with _ | _ | _ | _ | _ | e
  · rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, line, len, h6, h7⟩
    · exact .inl ⟨h1, h2, h3, frame h4 fun _ hw => absurd hw List.not_mem_nil, h5.move hm⟩
    · exact .inr ⟨h1, h2, h3, h4, frame h5 fun _ hw => bodyW_at (capW_sub (headW_sub hw)), line, len,
        scr_move h6 (fun b hb => by rw [h7]; exact hb) hm, h7⟩
  · obtain ⟨hi, h1, h2, h3, h4⟩ := h
    exact ⟨hi, h1.move hm, h2, h3, h4.imp (fun ⟨h5, h6, h7⟩ => ⟨h5, h6, frame h7 fun _ hw =>
      bodyW_at (capW_sub (headW_sub (proW_sub (cell := cellOf D c) hw)))⟩) fun ⟨h5, h6⟩ => ⟨h5, frame h6 fun _ hw =>
        bodyW_at (capW_sub (headW_sub hw))⟩⟩
  · obtain ⟨hi, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨hi, h1.move hm, h2, h3, h4, h5, ⟨h6.r13, h6.rbp, h6.r14, h6.r15⟩, frame h7 fun _ hw =>
      bodyW_at (capW_sub hw)⟩
  · obtain ⟨hi, line, len, ⟨h1, h2⟩ | ⟨sv, nc, Z, hG, h'⟩⟩ := h
    · exact ⟨hi, line, len, .inl ⟨h1, ready h1 h2⟩⟩
    have ht : ∀ b ∈ lineTok line, b ∈ tk := fun b hb => by
      rcases h' with ⟨h1, -⟩ | ⟨q, h1, -⟩
      · rw [h1]
        exact hb
      · rw [h1]
        exact List.mem_cons_of_mem _ hb
    refine ⟨hi, line, len, .inr ⟨sv, nc, ⟨Z.rsp, scr_move Z.scr ht hm, Z.nums, ?_⟩, grows hG, ?_⟩⟩
    · exact Z.place.imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, mid h3⟩) fun ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2, mid h3, w8 (o := 24) rfl (by decide) h4⟩
    · exact h'.imp id fun ⟨q, h1, h2, h3, h4⟩ => ⟨q, h1, h2, w8 (o := 16) rfl (by decide) h3, h4⟩
  · obtain ⟨hi, ⟨line, len, h1, h2⟩ | ⟨line, len, sv, nc, q, h1, F, hG⟩⟩ := h
    · exact ⟨hi, .inl ⟨line, len, h1, ready h1 h2⟩⟩
    · exact ⟨hi, .inr ⟨line, len, sv, nc, q, h1, ⟨F.pc, F.rsp, F.bare.congr fun q hq => hm q (.inl hq), F.nums,
        mid F.mid, F.align⟩, grows hG⟩⟩
  · exact h

/-- **A claim whose call of the sink runs** keeps what it needs. -/
theorem IpFrm.move (h : IpFrm k D x c m0 i m1 tk d)
    (hs : ∀ o, 8 ≤ o → o < 168 → d'.get? (fr m0 o) = d.get? (fr m0 o))
    (hm : ∀ q, Mine D c tk q → d'.get? q = d.get? q) : IpFrm k D x c m0 i m1 tk d' := by
  obtain ⟨line, len, h1, h2, h3, h4⟩ := h.scr
  exact { h with
    frame := h.frame.move (fun _ hw => bodyW_at (capW_sub (headW_sub hw))) fun o h8 ho _ => hs o h8 ho
    scr := ⟨line, len, scr_move h1 (fun b hb => by rw [h2]; exact hb) hm, h2, h3, h4⟩ }

end

end

#guard_axioms IpAt.mine_apart
#guard_axioms IpBd.move
#guard_axioms IpGlob.view_move

end ProverX64V3Clmul.Ntt.Deep
