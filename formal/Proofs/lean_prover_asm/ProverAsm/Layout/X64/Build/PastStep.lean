module

public import ProverAsm.Layout.X64.Build.PastL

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

/-- What is not data memory at a later point was the runtime's at the start or was not data memory then. -/
theorem Past.none (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : Past rt S σ0 T pool wp cell sc a it m0 σ d) {q : BitVec 64} (hn : (d.dmem.get? q).isNone) :
    σ0.own q ∨ Unm m0 q :=
  Classical.byContradiction fun hx ↦ by
  have hl := (P.toL h).none hn
  rcases hl with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨r, hr, -⟩
  · exact hx (.inl h1)
  · exact hx (.inr h1)
  · have := BarFix.mapped (P.rt.1.2.1.2.2 _ (((P.toL h).tls i hi).2.1 (line_pos h1))).1 h1
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · exact absurd hr List.not_mem_nil

/-- **From one point of the fragment to a later one, without a dispatch.** -/
theorem Past.step (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hrt : RtAt rt σ2 d2.dmem) (hlive : ∀ b ∈ σ0.live, b ∈ σ2.live)
    (hown : ∀ q, σ2.own q → σ0.own q ∨ Unm m0 q)
    (hnew : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ0.own q ∨ Unm m0 q) (hth : SameThreads σ σ2) (hhole : HoleKept d d2)
    (hk : KeptOff (fun q ↦ σ0.own q ∨ Unm m0 q) d.dmem d2.dmem)
    (hs : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ scratchRet m0 S q → ¬ Fragment.InFrag m0 2888 q →
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → d2.dmem.get? q = d.dmem.get? q) :
    Past rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ2 d2 :=
  ((P.toL h).step h rfl (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ hb ↦ hb) (fun _ h ↦ h) (fun _ h ↦ h.elim) hrt
      (fun b hb _ _ ↦ hlive b hb)
    (fun i hi h0 ↦ hlive _ ((lines0 h i hi).2.1 h0)) (fun q hq ↦ looseF_own (hown q hq)) (fun b hb hb1 q hq ↦
    looseF_own (hnew b hb hb1 q hq)) hth hhole
    (fun q hn hm ↦ hk q (fun hx ↦ hn (looseF_own hx)) hm) fun q hm hn h1 h2 h3 _ ↦
    hs q hm (fun ho ↦ hn (looseF_own (.inl ho))) h1 h2 h3).toPast h

/-- A frame byte is none of the runtime's and of the GOT's, and is data memory. -/
theorem Past.inFrag (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {it : BitVec 64}
    (P : Past rt S σ0 T pool wp cell sc a it m0 σ d) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome :=
  (P.toL h).inFrag h hS hq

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
    (P : Past rt S σ0 T pool wp cell sc a it m0 σ d) (hSr : Sr + 8 ≤ S) (hd : rspOf d = Fragment.fragBase m0) :
    RtPre rt Sr σ d :=
  (P.toL h).pre h hSr hd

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
