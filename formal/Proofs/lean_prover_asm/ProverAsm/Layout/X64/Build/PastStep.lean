module

public import ProverAsm.Layout.X64.Build.Past
public import ProverX64V3Clmul.Mle.FillTab.Disp

/-!
# The runtime and the pool along the build after a dispatch

`Past` says what the runtime, the pool and all other memory are from the start (`m0`), also after a dispatch. These lemmas carry it across the
fragment's own code between two dispatches, for every thread count.

- `Past.step`: from `σ` in `d` to `σ2` in `d2`, where each byte of the start's data memory that is none of the runtime's, of the stack, of the
  frame and `IN_TASK`'s is the same: the pool, its threads' memory, the scratches' cells and the statics are among these bytes.
- `Past.write`: writes in the frame, in `IN_TASK` and in blocks handed out along the fragment.
- `Past.call`: a call into the runtime that can write frame bytes and take back blocks handed out along the fragment.
- `Past.handed`: a block that such a call hands out is `FreshK`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 σ σ2 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 d d1 d2 : MachineData}

/-- **A static that a dispatch reads** is none of what code that dispatches may write. -/
theorem static_dispatch (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) (hm : (m0.dmem.get? q).isSome) : ¬ DispatchMem S σ0 pool wp T sc m0 q := by
  have hx := pool_byte h (.inl (.inr hq))
  rintro (hs | ho | hu | (hp | ⟨hT, hp⟩) | ⟨i, hi, hc | hl⟩ | ho | hu)
  · refine hx.2.1 ?_
    unfold scratch at hs
    unfold scratchRet
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  · exact hx.1 ho
  · exact unm_none hu hm
  · exact h.frame.sharedApart.1 q hp hq
  · have hy := h.2.2.2.2.1.2.2.1 hT q hp
    rcases hq with hq | hq | hq | hq
    · exact hy.2.2.1 (.inl hq)
    · exact hy.2.2.1 (.inr (.inl hq))
    · exact hy.2.2.1 (.inr (.inr hq))
    · exact hy.2.2.2 hq
  · exact hx.2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hc⟩
  · exact hx.2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  · exact hx.1 ho
  · exact unm_none hu hm

/-- A byte that neither code that dispatches nor the fragment writes: data memory, none of the runtime's, of the stack, the frame and `IN_TASK`. -/
theorem off_dispatch (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it q : BitVec 64}
    (hq : ¬ (DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨ InRange it 1 q)) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange it 1 q := by
  have hm : (m0.dmem.get? q).isSome := by
    cases hc : m0.dmem.get? q with
    | some _ => rfl
    | none => exact absurd (.inl (.inr (.inr (.inl (by rw [hc]; rfl))))) hq
  refine ⟨hm, fun ho ↦ hq (.inl (.inr (.inl ho))), fun hs ↦ ?_, fun hf ↦ hq (.inr (.inl hf)), fun hi ↦ hq (.inr (.inr hi))⟩
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · refine hq (.inl (.inl ?_))
    unfold scratchRet at hs
    unfold scratch
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1] at hs ⊢
    omega
  · refine hq (.inr (.inl (h.frame.inFrag_iff.2 ?_)))
    unfold scratchRet at hs
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1] at hs
    omega

/-- What is not data memory at a later point was the runtime's at the start or was not data memory then. -/
theorem Past.none (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : Past rt S σ0 T pool wp cell sc a it m0 σ d) {q : BitVec 64} (hn : (d.dmem.get? q).isNone) : σ0.own q ∨ Unm m0 q := by
  have live : ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q := fun b hb hin ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    have := (P.rt.1.2.1.2.2 b (P.live b hb)).1 j hj
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  by_cases hl : LooseA σ0 T sc a m0 q
  · rcases hl with (hl | hl | ⟨i, hi, hl⟩) | ⟨b, hb, hl⟩
    · exact .inl hl
    · exact .inr hl
    · exact absurd hl (live _ ((h.2.2.2.2.1.1.2.2.2.1 i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by
        unfold InRange at hl
        simp only [lineBlock, h0, Nat.mul_zero, Nat.not_lt_zero] at hl)))
    · exact absurd hl (live b (h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)))
  · refine .inr ?_
    unfold Unm
    cases hs : m0.dmem.get? q with
    | none => rfl
    | some _ =>
      have := P.kept q hl (by rw [hs]; rfl)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this

/-- **From one point of the fragment to a later one, without a dispatch.** -/
theorem Past.step (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hrt : RtAt rt σ2 d2.dmem) (hlive : ∀ b ∈ σ0.live, b ∈ σ2.live)
    (hown : ∀ q, σ2.own q → σ0.own q ∨ Unm m0 q)
    (hnew : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q) (hth : SameThreads σ σ2) (hhole : HoleKept d d2)
    (hk : KeptOff (fun q ↦ σ0.own q ∨ Unm m0 q) d.dmem d2.dmem)
    (hs : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ scratchRet m0 S q → ¬ Fragment.InFrag m0 2888 q →
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → d2.dmem.get? q = d.dmem.get? q) :
    Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ2 d2 := by
  have hth0 : SameThreads σ0 σ2 := ⟨hth.1.trans P.rt.2.2.2.2.2.2.2.1, hth.2.trans P.rt.2.2.2.2.2.2.2.2⟩
  have hk0 : KeptOff (LooseA σ0 T sc a m0) m0.dmem d2.dmem := fun q hn hm ↦
    hk q (fun hx ↦ hn (loose_own hx)) (P.kept q hn hm)
  have pb : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → (m0.dmem.get? q).isSome → d2.dmem.get? q = d.dmem.get? q := fun hq hm ↦
    have hb := pool_byte h hq
    hs _ hm hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
  have hready0 := P.rt.2.2.1
  have L : 2 ≤ T → CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ2 sc.lines d2.dmem := fun hT ↦
    CallSince.at_end (CallSince.step_to (P.since hT) hk0
      (h.2.2.2.2.1.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1 fun q hq ↦ by
        have hx : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inl ⟨hT, hq.elim
          (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide))) fun hq ↦ .inr (.inl hq)⟩)
        exact pb hx (pool_mapped h hT hx))
      (fun q hq ↦ loose_own (hown q hq)) (fun w hw q hq ↦ .inl (.inr (.inr ⟨w, hw, hq⟩))) hth0
  have htls : TlsScratch σ2 T sc.tbs sc.off sc.lines d2.dmem := fun i hi ↦ by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hready0.1.2.2.2.1 i hi
    obtain ⟨-, u2, -, -, u5, u6, -⟩ := h.2.2.2.2.1.1.2.2.2.1 i hi
    have cb := fun {q} hq ↦ cell_byte h hi (q := q) hq
    have no : ∀ {q}, ¬ σ0.own q → (m0.dmem.get? q).isSome → ¬ σ2.own q := fun h1 h2 ho ↦ (hown _ ho).elim h1 fun hu ↦ unm_none hu h2
    refine ⟨scratchAt_of t1 (fun q hq ↦ hs q (cb hq).2.2.2.2 (cb hq).1 (cb hq).2.1 (cb hq).2.2.1 (cb hq).2.2.2.1) fun j hj ↦ ?_,
      fun h0 ↦ hlive _ (u2 h0), t3, fun q hq ↦ ⟨no (cb hq).1 (cb hq).2.2.2.2, (t4 q hq).2⟩, (congrFun hth0.1 i).trans u5,
      fun q hq ↦ ?_, fun q hq b hb hin ↦ ?_⟩
    · have h0 : 0 < (sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)
      exact (hrt.2.1.2.2 _ (hlive _ (u2 h0))).1 j hj
    · obtain ⟨v1, v2, v3⟩ := u6 q hq
      exact ⟨hk q (fun hx ↦ hx.elim v2 fun hu ↦ unm_none hu v1) (t6 q hq).1, no v2 v1, v3⟩
    · have hm : (m0.dmem.get? q).isSome ∧ ¬ σ0.own q := hq.elim (fun hq ↦ ⟨(cb hq).2.2.2.2, (cb hq).1⟩) fun hq ↦ ⟨(u6 q hq).1, (u6 q hq).2.1⟩
      by_cases h0 : b ∈ σ.live
      · exact t7 q hq b h0 hin
      · exact (hnew b hb h0 q hin).elim hm.2 fun hu ↦ unm_none hu hm.1
  have hidle : 2 ≤ T → PoolIdle pool wp T d2.dmem := fun hT ↦ (PoolIdle.of_pre (hready0.1.2.1 hT)).of_agree fun i hi ↦
    pb (.inl (.inl ⟨hT, .inl (inR _ hi)⟩)) (pool_mapped h hT (.inl (.inl ⟨hT, .inl (inR _ hi)⟩)))
  have hstat : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (m0.dmem.get? q).isSome → d2.dmem.get? q = m0.dmem.get? q := fun q hq hm ↦ by
    have hx := pool_byte h (.inl (.inr hq))
    rw [pb (.inl (.inr hq)) hm]
    exact P.same q fun hy ↦ hy.elim (static_dispatch h hq hm) fun hy ↦ hy.elim hx.2.2.1 hx.2.2.2.1
  have hready : PoolReady σ2 T pool wp cell sc d2.dmem := by
    have E := h.entryOk (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self
    have ed := entryM_dmem m0
    generalize entryM m0 = mE at E ed
    exact poolReady_of_since (lines := sc.lines) E (fun hT ↦ by rw [ed]; exact L hT) hth0 (fun b hb _ _ ↦ hlive b hb) htls hidle
      fun q hq hm ↦ by rw [ed] at hm ⊢; exact hstat q hq hm
  refine ⟨⟨hrt, fun b hb _ _ ↦ hlive b hb, hready, fun q hq ↦ poolMem_thr (m := m0) hq.1 (L hq.1) hq,
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hb0 q hq ↦ ?_, fun q hq ↦ (hown q hq).imp_right .inl, hth0⟩, hlive, hown,
    fun q hq hu ↦ hhole q hq (P.hole q hq hu), hk0, L, fun q hq ↦ ?_⟩
  · by_cases hb1 : b ∈ σ.live
    · exact P.rt.2.2.2.2.2.1 b hb1 hb0 q hq
    · exact loose_own (hnew b hb hb1 q hq)
  · obtain ⟨g1, g2, g3, g4, g5⟩ := off_dispatch h hq
    exact (hs q g1 g2 g3 g4 g5).trans (P.same q hq)

/-- A frame byte is none of the runtime's and of the GOT's, and is data memory. -/
theorem Past.inFrag (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {it : BitVec 64}
    (P : Past rt S σ0 T pool wp cell sc a it m0 σ d) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome := by
  have hF := h.frame
  refine ⟨hF.not_own h.rtPre.1 hS (X := fun _ ↦ False) (fun _ h ↦ h.elim) (fun p h ↦ (P.own p h).elim .inl fun u ↦ .inr (.inl u)) hq,
    fun l hl i hi hin ↦ hF.gotApart l hl i hi (BarFix.one hin ▸ hq), ?_⟩
  cases hs : d.dmem.get? q with
  | some _ => rfl
  | none => exact ((P.none h (by rw [hs]; rfl)).elim (hF.byte hq).1 fun hu ↦ unm_none hu (hF.isSome h.rtPre.1 hS hq)).elim

/-- **Across writes** in `W`: data memory, none of the runtime's bytes and no GOT slot's, and each in the frame, in `IN_TASK`, the runtime's at the
start or not data memory then. -/
theorem Past.write (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hk : Kept d.dmem d1.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d1.dmem W)
    (hW : ∀ q, W q → ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome ∧
      (Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ σ0.own q ∨ Unm m0 q)) :
    Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1 := by
  refine P.step h (ProverX64V3Clmul.Runtime.RtAt.of_same P.rt.1 hk hs (fun q hq ↦ (hW q hq).1) fun l hl i hi hq ↦
      (hW _ hq).2.1 l hl i hi (BarFix.self _)) P.live P.own (fun b hb hn ↦ absurd hb hn) ⟨rfl, rfl⟩ (fun q _ hn ↦ ?_) (fun q _ hm ↦ hk q hm)
    fun q hm hn _ hf hi ↦ hs q fun hw ↦ ?_
  · rw [hs q fun hw ↦ ?_]
    · exact hn
    · have := (hW q hw).2.2.1
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  · rcases (hW q hw).2.2.2 with h1 | h1 | h1 | h1
    · exact hf h1
    · exact hi h1
    · exact hn h1
    · exact unm_none h1 hm

/-- **Across a call into the runtime**, entered at the frame's base with `Sr + 8 ≤ S` bytes. The caller gives it `G`: frame bytes, and blocks
handed out along the fragment (`Rel` among them), which it can unmap. -/
theorem Past.call (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1) (hSr : Sr + 8 ≤ S) (hrsp : rspOf d1 = Fragment.fragBase m0)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel rt Sr σ σ2 G Rel d1 d2) (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨ σ0.own q ∨ Unm m0 q)
    (hRel : ∀ q, Rel q → σ0.own q ∨ Unm m0 q) (hng : ∀ q, σ2.own q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ σ0.own q ∨ Unm m0 q)
    (hl : ∀ b ∈ σ0.live, b ∈ σ2.live)
    (hn : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ σ0.own q ∨ Unm m0 q) (hh : HoleKept d1 d2) :
    Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ2 d2 := by
  obtain ⟨⟨-, hk⟩, hinv, hla, hso, -, hgs, hth⟩ := hpost
  have src : ∀ {q}, σ.own q ∨ (d1.dmem.get? q).isNone ∨ σ0.own q ∨ Unm m0 q → σ0.own q ∨ Unm m0 q := fun hx ↦
    hx.elim (P.own _) fun hx ↦ hx.elim (P.none h) id
  refine P.step h ⟨hinv, hla, hgs⟩ hl (fun q hq ↦ src (hng q hq)) (fun b hb hb1 q hq ↦ src (hn b hb hb1 q hq)) hth hh
    (fun q hx hm ↦ hk q (fun hy ↦ hx (hy.elim (P.own q) (hRel q))) hm) fun q hm ho hsc hf hi ↦ hso q fun hx ↦ ?_
  have no : ¬ (σ0.own q ∨ Unm m0 q) := fun hx ↦ hx.elim ho fun hu ↦ unm_none hu hm
  rcases hx with h1 | h1 | h1 | h1
  · exact no (P.own q h1)
  · refine hsc (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp ?_)
    unfold scratch at h1
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · exact (hG q h1).elim hf no
  · exact no (P.none h h1)

/-- **A callee's runtime precondition**, entered at the frame's base. -/
theorem Past.pre (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : Past rt S σ0 T pool wp cell sc a it m0 σ d) (hSr : Sr + 8 ≤ S) (hd : rspOf d = Fragment.fragBase m0) : RtPre rt Sr σ d := by
  have hk : KeptOff σ0.own m0.dmem d.dmem := fun q hn hm ↦ by
    cases hs : d.dmem.get? q with
    | some _ => rfl
    | none => exact ((P.none h (by rw [hs]; rfl)).elim hn fun hu ↦ unm_none hu hm).elim
  exact Fragment.callee_rtPre_rt h.rtPre hSr hd (KeptOff.rel hk) P.rt.1.1 P.rt.1.2.1 P.rt.1.2.2 P.own

/-- **A block that a call into the runtime hands out along the fragment.** `G` is what the caller gives: blocks handed out along the fragment. -/
theorem Past.handed (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : Past rt S σ0 T pool wp cell sc a it m0 σ d1) {G : BitVec 64 → Prop} (hG : ∀ q, G q → σ0.own q ∨ Unm m0 q) {p : BitVec 64} {n : Nat}
    (hH : Handed Sr σ σ2 G d1 d2 p n) (hl : (p, n) ∈ σ2.live) (hn : 0 < n) : FreshK σ0 σ2 m0 (p, n) d2 := by
  have hby : ∀ i < n, σ0.own (p + BitVec.ofNat 64 i) ∨ Unm m0 (p + BitVec.ofNat 64 i) := fun i hi ↦
    (hH.2.2 i hi).1.elim (P.own _) fun h1 ↦ h1.elim (P.none h) (hG _)
  refine ⟨hl, fun h0 ↦ ?_, hH.1, hH.2.1, hby⟩
  have hla := h.rtPre.2.2.1
  rcases hby 0 hn with h1 | h1
  · exact hla.1 _ h0 0 hn h1
  · exact unm_none h1 ((hla.2.2 _ h0).1 0 hn)

end

end ProverAsm.Layout.X64.Build
