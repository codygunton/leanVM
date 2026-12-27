module

public import ProverX64V3Clmul.Ntt.Deep.IpSite
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on the pool: its frame, and a segment's end

- `fr_toNat`, `fr_stk`, `above`: the frame on the claim's stack, and the bytes above a callee's stack.
- `Frame.move`, `Frame.sub`: the frame where its bytes agree.
- `IpAt.use`, `IpAt.foot`, `IpGlob.solid`: the site's facts in the form that `SegQuiet` and `SegAlloc` ask for.
- `IpGlob.step`: what holds between two moves holds after a segment of a claim.
- `own_of_post`: the end of a segment in `LocalJob`'s form (`SegPost`) is one in `TrampOk`'s (`OwnNext`). So the lemmas
  on the calls of the runtime serve this site too.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.HandOver (HoSinkRep)

set_option Elab.async false

public section

/-! ## The frame -/

section
variable {m0 m : MachineData} {N : Nat} {ws ws' : List (Nat × BitVec 64)} {d d' : DataMem}

theorem fr_add (m0 : MachineData) (o i : Nat) : fr m0 o + BitVec.ofNat 64 i = fr m0 (o + i) := by
  unfold fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fr_zero (m0 : MachineData) : fr m0 0 = rspOf m0 - BitVec.ofNat 64 160 := BitVec.add_zero _

/-- The return address is at offset 160. -/
theorem fr_top (m0 : MachineData) : fr m0 160 = rspOf m0 := by
  unfold fr
  exact BitVec.sub_add_cancel _ _

/-- An address `j` bytes below the entry's RSP. -/
theorem dn_toNat (h0 : StackOk m0 N) {j : Nat} (hj : j ≤ N) :
    (rspOf m0 - BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - j :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (Nat.le_trans hj h0.1)

/-- A frame offset from an address `j` bytes below the entry's RSP. -/
theorem fr_dn (m0 : MachineData) {j : Nat} (hj : 160 ≤ j) (hj' : j < 2 ^ 64) (o : Nat) :
    rspOf m0 - BitVec.ofNat 64 j + BitVec.ofNat 64 (j - 160 + o) = fr m0 o := by
  obtain ⟨i, rfl⟩ : ∃ i, j = 160 + i := ⟨j - 160, by omega⟩
  unfold fr
  rw [show 160 + i - 160 + o = i + o by omega, BitVec.ofNat_add, BitVec.ofNat_add]
  bv_omega

/-- The bytes from `j` below the entry's RSP up to the return address are on the claim's stack. -/
theorem dn_stk (h0 : StackOk m0 N) {j o : Nat} (hj : j ≤ N) (ho : o < j + 8) :
    scratchRet m0 N (rspOf m0 - BitVec.ofNat 64 j + BitVec.ofNat 64 o) := by
  have e := dn_toNat h0 hj
  have e0 := dn_toNat h0 (Nat.le_refl N)
  obtain ⟨h1, h2, -⟩ := h0
  have e1 : (rspOf m0 - BitVec.ofNat 64 j + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - j + o := by
    rw [toNat_add_ofNat _ _ (by omega), e]
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0, e1]
  omega

/-- They are above the stack of a callee entered at `j` below. -/
theorem dn_above (h0 : StackOk m0 N) {S j o : Nat} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : S + j ≤ N)
    (ho : o < j + 8) : ¬ scratch m S (rspOf m0 - BitVec.ofNat 64 j + BitVec.ofNat 64 o) := by
  have e := dn_toNat h0 (j := j) (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e1 : (rspOf m0 - BitVec.ofNat 64 j + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - j + o := by
    rw [toNat_add_ofNat _ _ (by omega), e]
  have e2 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - j - S := by
    rw [hr, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e]
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2, e1]
  omega

theorem fr_toNat (h0 : StackOk m0 N) (hN : 160 ≤ N) {o : Nat} (ho : o < 168) :
    (fr m0 o).toNat = (rspOf m0).toNat - 160 + o := by
  have e := dn_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  unfold fr
  rw [toNat_add_ofNat _ _ (by omega), e]

theorem fr_stk (h0 : StackOk m0 N) (hN : 160 ≤ N) {o : Nat} (ho : o < 168) : scratchRet m0 N (fr m0 o) :=
  dn_stk h0 hN ho

/-- The frame is above the stack of a callee entered at `j` below the entry's RSP. -/
theorem fr_above (h0 : StackOk m0 N) {S j o : Nat} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (h160 : 160 ≤ j)
    (hj : S + j ≤ N) (ho : o < 168) : ¬ scratch m S (fr m0 o) := by
  have h2 := h0.1
  have h3 := (rspOf m0).isLt
  rw [← fr_dn m0 h160 (by omega) o]
  exact dn_above h0 hr hj (by omega)

theorem fr_nw (h0 : StackOk m0 N) (hN : 160 ≤ N) : NoWrap (fr m0 0) 168 := by
  have e := fr_toNat h0 hN (o := 0) (by decide)
  have h1 := h0.1
  have h2 := h0.2.1
  unfold NoWrap
  omega

theorem fr_in (h0 : StackOk m0 N) (hN : 160 ≤ N) {q : BitVec 64} (hq : InRange (fr m0 0) 168 q) :
    scratchRet m0 N q := by
  rw [← BarFix.at_off (fr m0 0) q, fr_add, Nat.zero_add]
  exact fr_stk h0 hN hq

/-- The slots of the frame's words: none is the spill slot at 16. -/
theorem bodyW_at {x : IpArgs} {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ bodyW x m0 cell) :
    8 ≤ w.1 ∧ w.1 + 8 ≤ 160 ∧ (w.1 + 8 ≤ 16 ∨ 24 ≤ w.1) := by
  simp only [bodyW, capW, headW, proW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp

theorem capW_sub {x : IpArgs} {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ capW x m0 cell) :
    w ∈ bodyW x m0 cell := List.mem_cons_of_mem _ hw

theorem headW_sub {x : IpArgs} {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ headW x m0 cell) :
    w ∈ capW x m0 cell := by
  unfold capW
  iterate 7 refine List.mem_cons_of_mem _ ?_
  exact hw

theorem proW_sub {x : IpArgs} {cell : BitVec 64} {w : Nat × BitVec 64} (hw : w ∈ proW x m0) :
    w ∈ headW x m0 cell := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

/-- The frame with fewer words. -/
theorem Frame.sub (h : Frame ws m0 d) (hs : ∀ w ∈ ws', w ∈ ws) : Frame ws' m0 d :=
  ⟨fun w hw => h.words w (hs w hw), h.ret⟩

/-- **The frame survives** a change of memory that keeps its bytes but the spill slot's. -/
theorem Frame.move (h : Frame ws m0 d) (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + 8 ≤ 160 ∧ (w.1 + 8 ≤ 16 ∨ 24 ≤ w.1))
    (hs : ∀ o, 8 ≤ o → o < 168 → (o < 16 ∨ 24 ≤ o) → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Frame ws m0 d' := by
  refine ⟨fun w hin => (h.words w hin).of_agree fun i hi => ?_, fun j hj => ?_⟩
  · have := hw w hin
    rw [fr_add]
    exact hs _ (by omega) (by omega) (by omega)
  · have e := hs (160 + j) (by omega) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h.ret j hj)

/-- A word of the frame, as a walk loads it. -/
theorem Frame.load [Kraken.Labels] {env : Env} (h : Frame ws m0 env.mem0) (hb : env.base 0 = fr m0 0) {o : Nat}
    {v : BitVec 64} (hw : (o, v) ∈ ws) : env.load 0 o 8 = v := by
  have e : env.load 0 o 8 = BitVec.ofNat 64 v.toNat := ProverX64V3Clmul.Trace.eval_load (by
    have e := h.words _ hw
    rwa [← Nat.zero_add o, ← fr_add, ← hb] at e)
  rw [e]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' _

end

/-! ## The site -/

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 : MachineData} {i e : Nat} {γ γ' : Ghost} {M M' : DataMem} {q : BitVec 64}

/-- A byte that the claims share. -/
theorem IpAt.use (o : IpAt D x k ka kf kr N0 P Bad) (hq : x.R q) : ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := o.rs q hq
  exact ⟨h1, h2, fun h => h3 (src_iff.2 h), h5⟩

/-- The blocks in a worker's hands are memory that the runtime could hand out. -/
theorem IpGlob.hands (g : IpGlob D x P M γ) (hcl : ClaimOf D.T D.job.tasks c) (hq : InWords (γ.tok c.worker) q) :
    RtMem D.σ D.T D.lines D.mem q := src_iff.1 (g.pool.tok _ hcl.2.2 q hq)

theorem IpAt.foot (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) (hcl : ClaimOf D.T D.job.tasks c) :
    FootOk D (fun _ _ => False) c γ where
  rows _ h := h.elim
  cells := o.cells
  hands _ hq := g.hands hcl hq

theorem IpGlob.solid (g : IpGlob D x P M γ) : Solid D γ M := fun q hm hr => by
  obtain ⟨h1, h2, h3, -⟩ := g.pool.plain (fun h => hr (src_iff.1 h)) hm
  exact ⟨h1, h2, h3⟩

/-- The job's words now. -/
theorem IpGlob.region (g : IpGlob D x P M γ) {r : BitVec 64 × Nat} (hr : r ∈ x.rs) :
    ∀ j < r.2, M.get? (r.1 + BitVec.ofNat 64 j) = D.mem.get? (r.1 + BitVec.ofNat 64 j) := fun _ hj =>
  g.words _ (.inl ⟨r, hr, ProverAsm.Runtime.inRange_ofLt hj⟩)

theorem IpGlob.usize (g : IpGlob D x P M γ) {a : BitVec 64} {n v : Nat} (h : UsizeAt D.mem (off a n) v) {r : Nat}
    (hr : (a, r) ∈ x.rs) (hn : n + 8 ≤ r) : UsizeAt M (off a n) v :=
  ProverAsm.Bus.X64.UsizeAt.of_eq h fun j hj => by
    have e := g.region hr (n + j) (by simp only; omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at e

omit [Host] in
/-- The footprint of a claim's own code: its stack, its worker's cell, and the blocks in its worker's hands. -/
theorem jWr_own (h : jWr D True (fun _ _ => False) c m0 γ q) :
    scratchRet m0 D.S q ∨ InRange (cellOf D c) scratchCellBytes q ∨ InWords (γ.tok c.worker) q :=
  (LocalJob.jWr_cases h).elim False.elim (Or.imp_right (Or.imp_left And.right))

omit [Host] in
theorem jWr_stk (h : scratchRet m0 D.S q) : jWr D True (fun _ _ => False) c m0 γ q := .inr (.inl h)

omit [Host] in
theorem jWr_cell (h : InRange (cellOf D c) scratchCellBytes q) : jWr D True (fun _ _ => False) c m0 γ q :=
  .inr (.inr (.inl ⟨trivial, h⟩))

omit [Host] in
theorem jWr_tok (h : InWords (γ.tok c.worker) q) : jWr D True (fun _ _ => False) c m0 γ q := by
  obtain ⟨b, hb, hq⟩ := h
  exact .inr (.inr (.inr ⟨b, hb, .inl trivial, hq⟩))

/-- The claims share no byte of a claim's footprint. -/
theorem IpAt.off_foot (o : IpAt D x k ka kf kr N0 P Bad) (g : IpGlob D x P M γ) (hcl : ClaimOf D.T D.job.tasks c)
    (hrsp : rspOf m0 = D.stk c.worker) (hq : x.R q) : ¬ jWr D True (fun _ _ => False) c m0 γ q := fun h => by
  obtain ⟨h1, -, h3, h4⟩ := o.use hq
  rcases jWr_own h with h | h | h
  · exact h1 (LocalJob.scratch_local hrsp hcl h)
  · exact h4 _ hcl.2.2 h
  · exact h3 (g.hands hcl h)

/-- **What a segment of claim `c` leaves**, from the clauses of its end:

- what holds between two moves holds still;
- each block that no worker holds was held by none before;
- the other workers' scratches are at rest if they were. -/
theorem IpGlob.step (g : IpGlob D x P M γ) (o : IpAt D x k ka kf kr N0 P Bad) (hG : GhostOk D.rt D.T γ M)
    (hcl : ClaimOf D.T D.job.tasks c) (hrsp : rspOf m0 = D.stk c.worker) (hG' : GhostOk D.rt D.T γ' M')
    (hs : GhostStep c.worker γ γ' M M') (hgone : ∀ q, γ'.gone q → γ.gone q ∨ InWords (γ.tok c.worker) q)
    (hnew : ∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker → b ∈ γ'.tok c.worker)
    (hhole : ∀ p, InHole p → (M.get? p).isNone → (M'.get? p).isNone)
    (hsame : SameOutside M M' fun q => (jWr D True (fun _ _ => False) c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨
      (M.get? q).isNone) :
    IpGlob D x P M' γ' ∧ (∀ b, HeldBlock D.T γ' b → HeldBlock D.T γ b) ∧
      ∀ w < D.T, w ≠ c.worker → AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ' M' w := by
  have E := o.entryOk
  have hw := hcl.2.2
  have hnn : ∀ {q}, (M.get? q).isSome → ¬ (M.get? q).isNone := fun h1 h2 => not_isSome h2 h1
  have hS : Since D.T (entGhost D) γ' γ'.rt.live D.mem M' :=
    since_blocks (g.pool.since.step (K' := γ.rt.live ++ γ'.rt.live) hw hG.2.1 hs
      (fun b hb => List.mem_append_left _ hb) (fun b hb _ => .inl (List.mem_append_right _ hb)) hhole)
      fun _ hb _ => .inl hb
  refine ⟨⟨fun q hq => ?_, fun q hq => ?_, ⟨hS, fun q hq => ?_, fun w hw' q hq => ?_⟩, fun q hq => ?_⟩, fun b hb => ?_,
    fun v hv hne h => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := o.use hq
    obtain ⟨a1, a2, -⟩ := g.solid q h2 h3
    refine (hsame q ?_).trans (g.words q hq)
    rintro (h | h | h)
    · exact o.off_foot g hcl hrsp hq h.1
    · exact a2 h
    · exact hnn a1 h
  · refine hs.1 q ?_ (g.loc q hq)
    rintro (h | h)
    · exact E.loc_src hq (g.pool.since.own q h)
    · exact E.loc_src hq (g.pool.tok _ hw q h)
  · exact (hgone q hq).elim (g.pool.gone q) (g.pool.tok _ hw q)
  · obtain ⟨b, hb, hin⟩ := hq
    rcases hS.held w hw' b hb with ⟨v, hv, h⟩ | h
    · exact .inr (.inr ⟨v, hv, b, h, hin⟩)
    · exact hS.born b (hG'.2.1 w hw' b hb) h q hin
  · refine (hsame q ?_).trans (g.same q hq)
    rintro (h | h | h)
    · rcases jWr_own h.1 with h | h | h
      · exact hq (.inl (LocalJob.scratch_local hrsp hcl h))
      · exact hq (.inr (.inr (.inr (.inr (.inr ⟨_, hw, h⟩)))))
      · exact hq (.inr (.inl (g.pool.tok _ hw q h)))
    · exact hq (.inr (.inl (g.pool.since.own q h)))
    · exact hq (.inr (.inl (g.pool.back h)))
  · obtain ⟨hl, ht⟩ := hb
    have h0 : ¬ (b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker) := fun h => ht _ hw (hnew b hl h)
    rw [not_or, Classical.not_not] at h0
    refine ⟨h0.1, fun v hv hb => ?_⟩
    by_cases e : v = c.worker
    · rw [e] at hb
      exact h0.2 hb
    · rw [← hs.2.1 v e] at hb
      exact ht v hv hb
  · obtain ⟨line, h1, h2⟩ := h
    have h2' : γ'.tok v = lineTok line := (hs.2.1 v hne).trans h2
    refine ⟨line, LocalJob.scratchAt_congr h1 (fun q hq => hsame q ?_) (LocalJob.mapped_line (γ := γ') (w := v) h2'
      fun b hb => (hG'.1.2.1.2.2 b (hG'.2.1 v hv b hb)).1), h2'⟩
    have hns := E.cell_src hv hq
    rintro (h | h | h)
    · rcases jWr_own h.1 with h | h | h
      · exact E.cell_loc hv hq (LocalJob.scratch_local hrsp hcl h)
      · exact E.cell_apart hv hw hne hq h
      · exact hns (g.pool.tok _ hw q h)
    · exact hns (g.pool.since.own q h)
    · exact hns (g.pool.back h)

end

section
variable [Host] {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {Q : DataMem × (Claim → Loc) → Prop} {c : Claim} {m0 : MachineData} {i e : Nat} {γ : Ghost} {st st' : MachineState}
  {s : DataMem × (Claim → Loc)}

/-- `SegPost` for this site: no rows, no fact of the claim's. -/
abbrev Post0 (D : Disp) (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim)
    (m0 : MachineData) (e : Nat) (γ : Ghost) (st : MachineState) (fr : BitVec 64 → Prop) (st' : MachineState) : Prop :=
  SegPost D True False (fun _ _ => False) (fun _ _ _ => True) (fun _ => 0) B c m0 e γ st fr st'

/-- **The end of a segment**, with the next position left open. -/
theorem next_of_post (o : IpAt D x k ka kf kr N0 P Bad) (hG : GhostOk D.rt D.T γ st.data.dmem)
    (g : IpGlob D x P st.data.dmem γ) (hcl : ClaimOf D.T D.job.tasks c) (hrsp : rspOf m0 = D.stk c.worker)
    {fr : BitVec 64 → Prop} {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (h : Post0 D B c m0 e γ st fr st')
    (hn : ∀ γ', B c m0 (e + 1) (γ'.tok c.worker) st' → GhostOk D.rt D.T γ' st'.data.dmem →
      IpGlob D x P st'.data.dmem γ' → match nextPos (ipTramp D x k ka kf P).np (ipTramp D x k ka kf P).ne
          (fun c i ↦ (P.segs c i).length) c (.own i e) with
        | some (.own i' e') => (ipTramp D x k ka kf P).Own c m0 i' e' γ' st' s
        | some (.call i' _) => ∃ m1, st' = ⟨m1, P.sink.entry⟩ ∧ EntOk (ipTramp D x k ka kf P) c m0 i' γ' m1 ∧
            SinkCallAt D.rt P.S P.sink P.J P.H γ'.rt (P.first + i' * 2 ^ P.k) (P.blk (P.first + i' * 2 ^ P.k)) m1 ∧
            RtFresh P.j γ'.rt m1.dmem ∧ (∀ q, scratchRet m1 P.S q → ¬ Bad q) ∧
            (ipTramp D x k ka kf P).Frm c m0 i' m1 γ' m1.dmem s
        | none => (ipTramp D x k ka kf P).Fin c m0 γ' st' s) :
    OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s fr none st' := by
  obtain ⟨γ', bs, hB, hG', hg, hfr, -, -, hgone, hnew, -, hhole, hsame, hbs⟩ := h
  have hbs : bs = [] := by rwa [ite_eq_right (Nat.succ_ne_zero e)] at hbs
  subst hbs
  obtain ⟨g', h1, h2⟩ := g.step o hG hcl hrsp hG' hg hgone (fun b hb h => (hnew b hb h).resolve_left List.not_mem_nil)
    hhole hsame
  unfold OwnNext
  exact ⟨rfl, γ', hg, h1, hfr, h2, hG', g', fun q hq => hsame q fun h => hq (h.imp And.left (Or.imp_right .inl)),
    hn γ' hB hG' g'⟩

/-- **The end of a segment before the last one of a block.** -/
theorem own_of_post (o : IpAt D x k ka kf kr N0 P Bad) (hG : GhostOk D.rt D.T γ st.data.dmem)
    (g : IpGlob D x P st.data.dmem γ) (hcl : ClaimOf D.T D.job.tasks c) (hrsp : rspOf m0 = D.stk c.worker)
    (hi : i < c.stop) (he : e + 1 < 5) {fr : BitVec 64 → Prop} (h : Post0 D (IpBd k ka kf D x i) c m0 e γ st fr st') :
    OwnNext D P (ipTramp D x k ka kf P) Bad c m0 i e γ st s fr none st' := by
  refine next_of_post o hG g hcl hrsp h fun γ' hB _ _ => ?_
  have hN : nextPos (ipTramp D x k ka kf P).np (ipTramp D x k ka kf P).ne (fun c i ↦ (P.segs c i).length) c (.own i e) =
      some (.own i (e + 1)) := by
    show (if i < c.stop then (if e + 1 < 5 then some (SinkPos.own i (e + 1)) else some (.call i 0))
      else if e + 1 < 1 then some (.own i (e + 1)) else none) = _
    rw [ite_eq_left hi, ite_eq_left he]
  rw [hN]
  exact hB

end

end

#guard_axioms IpGlob.step
#guard_axioms own_of_post

end ProverX64V3Clmul.Ntt.Deep
