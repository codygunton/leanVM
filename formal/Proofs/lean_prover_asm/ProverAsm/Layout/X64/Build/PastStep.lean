module

public import ProverAsm.Layout.X64.Build.PastL

/-!
# The runtime and the pool along the build after a dispatch

`Past` says what the runtime, the pool and all other memory are from the start (`m0`), also after a dispatch. These
lemmas carry it across the fragment's own code between two dispatches, for every thread count.

- `Past.step`: from `σ` in `d` to `σ2` in `d2`, where each byte of the start's data memory that is none of the
  runtime's, of the stack, of the frame and `IN_TASK`'s is the same: the pool, its threads' memory, the scratches'
  cells and the statics are among these bytes.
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

variable [Kraken.Labels] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ σ2 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 d d1 d2 : MachineData}

/-- What is not data memory at a later point was the runtime's at the start or was not data memory then. -/
theorem PastAt.none (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d) {q : BitVec 64} (hn : (d.dmem.get? q).isNone) :
    σ0.own q ∨ Unm m0 q :=
  Classical.byContradiction fun hx ↦ by
  have no : (d.dmem.get? q).isSome → False := fun h1 ↦ by
    rw [Option.isNone_iff_eq_none.mp hn] at h1
    cases h1
  have hm : (m0.dmem.get? q).isSome := by
    cases hc : m0.dmem.get? q with
    | some _ => rfl
    | none => exact absurd (.inr (by unfold Unm; rw [hc]; rfl)) hx
  by_cases hl : LooseA σ0 T sc a m0 q
  · rcases hl with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨b, hb, h1⟩
    · exact hx (.inl h1)
    · exact hx (.inr h1)
    · exact no (BarFix.mapped (P.rt.1.2.1.2.2 _ (P.live _ ((lines0 h i hi).2.1 (line_pos h1)))).1 h1)
    · exact no (BarFix.mapped (P.rt.1.2.1.2.2 _ (P.live _ (taken_live h hb))).1 h1)
  · exact no (P.kept q hl hm)

/-- **With no pool, from one point of the fragment to a later one.** -/
theorem PastAt.step_cold {n : Nat} (h : BuildPreAt (.some n) rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : PastAt (some n) rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hrt : RtAt rt σ2 d2.dmem)
    (hlive : ∀ b ∈ σ0.live, b ∈ σ2.live) (hown : ∀ q, σ2.own q → σ0.own q ∨ Unm m0 q)
    (hnew : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q) (hth : SameThreads σ σ2)
        (hhole : HoleKept d d2)
    (hk : KeptOff (fun q ↦ σ0.own q ∨ Unm m0 q) d.dmem d2.dmem)
    (hs : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ scratchRet m0 S q → ¬ Fragment.InFrag m0 2888 q →
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → d2.dmem.get? q = d.dmem.get? q) :
    PastAt (some n) rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ2 d2 := by
  have n2 : ¬ 2 ≤ T := fun hT ↦ nomatch h.2.2.2.2.1.two hT
  have hth0 : SameThreads σ0 σ2 := ⟨hth.1.trans P.rt.2.2.2.2.2.2.2.1, hth.2.trans P.rt.2.2.2.2.2.2.2.2⟩
  have nown : ∀ {q}, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ (σ0.own q ∨ Unm m0 q) := fun h1 h2 hx ↦
      hx.elim h2 fun hu ↦ unm_none hu h1
  have stat : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (m0.dmem.get? q).isSome → d2.dmem.get? q = m0.dmem.get? q :=
          fun q hq hm ↦ by
    have hb := pool_byte h (.inl (.inr hq))
    refine (hs q hm hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1).trans (P.same q ?_)
    rintro (hy | hy | hy)
    · exact static_dispatch h hq hm hy
    · exact hb.2.2.1 hy
    · exact hb.2.2.2.1 hy
  have htls : TlsScratch σ2 T sc.tbs sc.off sc.lines d2.dmem := fun i hi ↦ by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := P.rt.2.2.1.tls i hi
    obtain ⟨-, u2, -, -, u5, u6, -⟩ := lines0 h i hi
    have cb := fun {q} hq ↦ cell_byte h hi (q := q) hq
    have wf := fun {q} hq ↦ word_firm h hi (q := q) hq
    have wo : ∀ {q}, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs i q →
        ¬ (σ0.own q ∨ Unm m0 q) :=
      fun hq hx ↦ (wf hq).2 (.inl (hx.imp_right .inl))
    refine ⟨scratchAt_of t1 (fun q hq ↦ hs q (cb hq).2.2.2.2 (cb hq).1 (cb hq).2.1 (cb hq).2.2.1 (cb hq).2.2.2.1) fun j
        hj ↦ ?_,
      fun h0 ↦ hlive _ (u2 h0), t3, fun q hq ↦ ⟨fun ho ↦ wo (.inl hq) (hown q ho), (t4 q hq).2⟩,
          (congrFun hth0.1 i).trans u5,
      fun q hq ↦ ⟨hk q (wo (.inr hq)) (P.kept q (wf (.inr hq)).2 (wf (.inr hq)).1), fun ho ↦ wo (.inr hq) (hown q ho),
          (u6 q hq).2.2⟩,
      fun q hq b hb hin ↦ ?_⟩
    · have h0 : 0 < (sc.lines i).2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)
      exact (hrt.2.1.2.2 _ (hlive _ (u2 h0))).1 j hj
    · by_cases h0 : b ∈ σ.live
      · exact t7 q hq b h0 hin
      · exact wo hq (hnew b hb h0 q hin)
  refine ⟨⟨hrt, fun b hb _ _ ↦ hlive b hb, noPool_same h.2.2.2.2.1 htls stat, fun q hq ↦ absurd hq.1 n2,
    fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb hb0 q hq ↦ ?_, fun q hq ↦ (hown q hq).imp_right .inl,
        hth0⟩, hlive, hown,
    fun q h1 h2 ↦ hhole q h1 (P.hole q h1 h2), fun q hq hm ↦ hk q (fun hx ↦ hq (.inl (hx.imp_right .inl)))
        (P.kept q hq hm),
    fun hT ↦ absurd hT n2, fun q hq ↦ ?_⟩
  · by_cases h1 : b ∈ σ.live
    · exact P.rt.2.2.2.2.2.1 b h1 hb0 q hq
    · exact .inl ((hnew b hb h1 q hq).imp_right .inl)
  · obtain ⟨g1, g2, g3, g4, g5⟩ := off_dispatch h hq
    exact (hs q g1 g2 g3 g4 g5).trans (P.same q hq)

/-- **From one point of the fragment to a later one, without a dispatch.** -/
theorem PastAt.step (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : PastAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hrt : RtAt rt σ2 d2.dmem)
    (hlive : ∀ b ∈ σ0.live, b ∈ σ2.live)
    (hown : ∀ q, σ2.own q → σ0.own q ∨ Unm m0 q)
    (hnew : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q) (hth : SameThreads σ σ2)
        (hhole : HoleKept d d2)
    (hk : KeptOff (fun q ↦ σ0.own q ∨ Unm m0 q) d.dmem d2.dmem)
    (hs : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ scratchRet m0 S q → ¬ Fragment.InFrag m0 2888 q →
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → d2.dmem.get? q = d.dmem.get? q) :
    PastAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ2 d2 :=
  match cold, h, P with
  | .some _, h, P => P.step_cold h hrt hlive hown hnew hth hhole hk hs
  | .none, h, P =>
  ((P.toL h).step h rfl (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ hb ↦ hb) (fun _ h ↦ h) (fun _ h ↦ h.elim) hrt
      (fun b hb _ _ ↦ hlive b hb)
    (fun i hi h0 ↦ hlive _ ((lines0 h i hi).2.1 h0)) (fun q hq ↦ looseF_own (hown q hq)) (fun b hb hb1 q hq ↦
    looseF_own (hnew b hb hb1 q hq)) hth hhole
    (fun q hn hm ↦ hk q (fun hx ↦ hn (looseF_own hx)) hm) fun q hm hn h1 h2 h3 _ ↦
    hs q hm (fun ho ↦ hn (looseF_own (.inl ho))) h1 h2 h3).toPast h

/-- A frame byte is none of the runtime's and of the GOT's, and is data memory. -/
theorem PastAt.inFrag (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {it : BitVec 64}
    (P : PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome :=
  have hf := frame_firm h hS (.inl hq)
  ⟨fun ho ↦ hf.2 (.inl ((P.own q ho).imp_right .inl)), fun x hx i hi hin ↦ h.frame.gotApart x hx i hi
      (BarFix.one hin ▸ hq), P.kept q hf.2 hf.1⟩

/-- **Across writes** in `W`: data memory, none of the runtime's bytes and no GOT slot's, and each in the frame, in
`IN_TASK`, the runtime's at the start or not data memory then. -/
theorem PastAt.write (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : PastAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hk : Kept d.dmem d1.dmem)
    {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d1.dmem W)
    (hW : ∀ q, W q → ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome ∧
      (Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ σ0.own q ∨ Unm m0 q)) :
    PastAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1 := by
  refine P.step h (ProverX64V3Clmul.Runtime.RtAt.of_same P.rt.1 hk hs (fun q hq ↦ (hW q hq).1) fun l hl i hi hq ↦
      (hW _ hq).2.1 l hl i hi (BarFix.self _)) P.live P.own (fun b hb hn ↦ absurd hb hn) ⟨rfl,
          rfl⟩ (fun q _ hn ↦ ?_) (fun q _ hm ↦ hk q hm)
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

/-- **Across a call into the runtime**, entered at the frame's base with `Sr + 8 ≤ S` bytes. The caller gives it `G`:
frame bytes, and blocks handed out along the fragment (`Rel` among them), which it can unmap. -/
theorem PastAt.call (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : PastAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1) (hSr : Sr + 8 ≤ S)
    (hrsp : rspOf d1 = Fragment.fragBase m0)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel rt Sr σ σ2 G Rel d1 d2) (hG : ∀ q,
        G q → Fragment.InFrag m0 2888 q ∨ σ0.own q ∨ Unm m0 q)
    (hRel : ∀ q, Rel q → σ0.own q ∨ Unm m0 q) (hng : ∀ q, σ2.own q → σ.own q ∨
        (d1.dmem.get? q).isNone ∨ σ0.own q ∨ Unm m0 q)
    (hl : ∀ b ∈ σ0.live, b ∈ σ2.live)
    (hn : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ σ0.own q ∨ Unm m0 q)
        (hh : HoleKept d1 d2) :
    PastAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ2 d2 := by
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
theorem PastAt.pre (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d) (hSr : Sr + 8 ≤ S) (hd : rspOf d = Fragment.fragBase m0) :
    RtPre rt Sr σ d := by
  have hst := h.rtPre.1
  have h8 := h.frame.1
  have hb := Fragment.fragBase_toNat (m := m0) h8
  have h1 := hst.1
  have h2 := hst.2.1
  have on : ∀ {q}, scratchRet d Sr q → scratchRet m0 S q := fun hq ↦ Fragment.callee_scratchRet hst hSr hd hq
  have firm : ∀ {q}, scratchRet d Sr q → ¬ LooseA σ0 T sc a m0 q := fun hq ↦ (stack_firm h (on hq)).2
  exact ⟨stackOk_of (by rw [hd, hb]; omega) (by rw [hd, hb]; omega) fun q hq ↦ P.kept q (firm hq)
      (stack_firm h (on hq)).1, P.rt.1.1, P.rt.1.2.1,
    fun q hq ho ↦ firm hq (.inl ((P.own q ho).imp_right .inl)), P.rt.1.2.2, fun x hx i hi hq ↦
        h.rtPre.2.2.2.2.2 x hx i hi (on hq)⟩

/-- **A block that a call into the runtime hands out along the fragment.** `G` is what the caller gives: blocks handed
out along the fragment. -/
theorem PastAt.handed (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d1) {G : BitVec 64 → Prop} (hG : ∀ q, G q → σ0.own q ∨
    Unm m0 q) {p : BitVec 64} {n : Nat}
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
