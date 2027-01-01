module

public import ProverAsm.Contract.Layout.PoolAtStartKept
public import ProverAsm.Layout.X64.Build.Past
public import ProverX64V3Clmul.Mle.FillTab.Disp

/-!
# The runtime and the pool at a later point of the build, whatever the workers' lines are

`Past` (`Past.lean`) has the workers' `SCRATCH` lines of the start and all blocks of the start live. After a dispatch
whose claims allocate
(`run`, D3) the lines are new and the old ones are gone, and from S4 on the fragment gives blocks back. `PastL` says
it
with the lines `l`, the
blocks `fr` given back so far (some of `a.taken`) and the bytes `Ex` of `TABLES` that a fill may have changed.

- `Past.toL`, `PastLAt.toPast`: `Past` is `PastL` at the start's lines, with no block given back and no byte of
  `TABLES`
changed.
- `PastLAt.of_parts`: `PastL` from its facts about the memory, the runtime, the pool's words and the lines.
- `PastLAt.step`: across code that does not dispatch; `PastLAt.write`: across writes; `PastLAt.call`: across a call
into the
runtime that may take blocks back.
- `PastLAt.none`, `PastLAt.inFrag`, `PastLAt.pre`, `PastL.handed`: what is not data memory, a frame byte, a callee's
precondition, a block handed out.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)

@[expose] public section

/-- What the fragment may leave unmapped after it gave back the blocks `fr`, and what its runtime may own then. -/
abbrev LooseF [Kraken.Labels] (σ0 : RtState) (T : Nat) (sc : Scratches) (fr : List (BitVec 64 × Nat))
    (m0 : MachineData) : BitVec 64 → Prop :=
  Loose σ0 T sc.lines fr m0.dmem

/-- `TABLES`' bytes. -/
abbrev TabB [Kraken.Labels] (q : BitVec 64) : Prop := InRange (addrOf gPowTablesLabel) 56 q

/-- **The runtime and the pool at a later point `d`**, with the runtime at `σ` and the workers' lines `l`, from the
start `m0`. -/
structure PastLAt [Kraken.Labels] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 →
    Prop) (σ : RtState)
    (d : MachineData) : Prop where
  rt : DispatchRtAt cold rt σ0 σ pool wp cell T sc a.taken l m0 d
  live : ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∉ fr → b ∈ σ.live
  own : ∀ q, σ.own q → LooseF σ0 T sc fr m0 q
  lines : ∀ i < T, ∀ q, InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → LooseF σ0 T sc fr m0 q
  new : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ q, InRange b.1 b.2 q → LooseF σ0 T sc fr m0 q
  hole : HoleKept m0 d
  kept : KeptOff (LooseF σ0 T sc fr m0) m0.dmem d.dmem
  since : 2 ≤ T → CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ l d.dmem
  same : SameOutside m0.dmem d.dmem fun q ↦ DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨
      InRange it 1 q ∨ InRegions fr q ∨ Ex q
  sub : ∀ b ∈ fr, b ∈ a.taken
  tab : ∀ q, Ex q → TabB q

/-- **`PastLAt` for a pool that is ready.** -/
abbrev PastL [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs)
    (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 →
    Prop) (σ : RtState) (d : MachineData) : Prop :=
  PastLAt none rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d

end

public section

variable [Kraken.Labels] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ σ2 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d d1 d2 : MachineData} {l l2 : Nat → BitVec 64 × Nat} {fr fr2 : List (BitVec 64 × Nat)}
      {Ex Ex2 : BitVec 64 → Prop}

/-! ## Loose bytes -/

omit [Kraken.Labels] in
theorem loose_mono {lines : Nat → BitVec 64 × Nat} {rs rs' : List (BitVec 64 × Nat)} {m : DataMem}
    (hs : ∀ b ∈ rs, b ∈ rs') {q : BitVec 64}
    (h : Loose σ0 T lines rs m q) : Loose σ0 T lines rs' m q := h.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, hs r hr, hin⟩

/-- What was the runtime's or not data memory is loose. -/
theorem looseF_own {q : BitVec 64} (h : σ0.own q ∨ Unm m0 q) : LooseF σ0 T sc fr m0 q := .inl (h.imp_right .inl)

/-- The blocks that the fragment gives back are live at the start. -/
theorem taken_live (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {b : BitVec 64 × Nat}
    (hb : b ∈ a.taken) : b ∈ σ0.live :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)

omit [Kraken.Labels] in
/-- A line with a byte is not empty. -/
theorem line_pos {x : BitVec 64 × Nat} {q : BitVec 64} (h : InRange (lineBlock x).1 (lineBlock x).2 q) : 0 < x.2 :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    unfold InRange at h
    simp only [lineBlock, h0, Nat.mul_zero, Nat.not_lt_zero] at h

/-- The start's lines. -/
theorem lines0 (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    TlsScratch σ0 T sc.tbs sc.off sc.lines
    m0.dmem :=
  h.2.2.2.2.1.tls

/-- **A byte of a worker's `SCRATCH` cell or of its thread's words** is data memory at the start and not loose. -/
theorem word_firm (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {i : Nat} (hi : i < T)
    {q : BitVec 64}
    (hq : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨ ThreadWord sc.tbs i q) :
    (m0.dmem.get? q).isSome ∧ ¬ LooseA σ0 T sc a m0 q := by
  obtain ⟨-, -, -, -, -, t6, t7⟩ := lines0 h i hi
  have hm : (m0.dmem.get? q).isSome ∧ ¬ σ0.own q :=
      hq.elim (fun hq ↦ ⟨(cell_byte h hi hq).2.2.2.2, (cell_byte h hi hq).1⟩)
    fun hq ↦ ⟨(t6 q hq).1, (t6 q hq).2.1⟩
  refine ⟨hm.1, ?_⟩
  rintro ((h1 | h1 | ⟨j, hj, h1⟩) | ⟨b, hb, h1⟩)
  · exact hm.2 h1
  · exact unm_none h1 hm.1
  · exact t7 q hq _ ((lines0 h j hj).2.1 (line_pos h1)) h1
  · exact t7 q hq b (taken_live h hb) h1

/-- **A byte of the pool, of its statics or of its threads** is data memory at the start for two threads or more, not
loose, and none of `TABLES`'. -/
theorem pool_firm (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q) (hm : (m0.dmem.get? q).isSome) : ¬ LooseA σ0 T sc a m0 q ∧
    ¬ TabB q := by
  obtain ⟨-, h2, -, h4⟩ := h.frame.sharedApart.2.2.2.1 q hq
  refine ⟨?_, fun hin ↦ h4 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
      List.mem_cons_self)), hin⟩⟩
  have hx := pool_byte h hq
  rintro ((h1 | h1 | ⟨j, hj, h1⟩) | h1)
  · exact h2 h1
  · exact unm_none h1 hm
  · exact hx.2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact hx.2.2.2.2.2.2 h1

/-- A block that is a line or taken: what is live at the start and off both is not loose. -/
theorem PastLAt.live_or {it : BitVec 64} (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {b : BitVec
    64 × Nat}
    (hb : b ∈ σ0.live) :
    b ∈ sc.blocks T ∨ b ∈ fr ∨ b ∈ σ.live := by
  by_cases h1 : b ∈ sc.blocks T
  · exact .inl h1
  · by_cases h2 : b ∈ fr
    · exact .inr (.inl h2)
    · exact .inr (.inr (P.live b hb h1 h2))

/-! ## `PastL` from its parts -/

/-- **`PastL` from its parts.** `hstat`: the statics that a dispatch reads are the start's. -/
theorem PastLAt.of_parts (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (hsub : ∀ b ∈ fr, b ∈ a.taken)
    (htab : ∀ q, Ex q → TabB q) (hrt : RtAt rt σ d.dmem) (hlive : ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∉ fr → b ∈ σ.live)
    (hown : ∀ q, σ.own q → LooseF σ0 T sc fr m0 q)
    (hlines : ∀ i < T, ∀ q, InRange (lineBlock (l i)).1 (lineBlock (l i)).2 q → LooseF σ0 T sc fr m0 q)
    (hnew : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ q, InRange b.1 b.2 q → LooseF σ0 T sc fr m0 q) (hth : SameThreads σ0 σ)
    (hhole : HoleKept m0 d)
    (hk : KeptOff (LooseF σ0 T sc fr m0) m0.dmem d.dmem) (L : 2 ≤ T → CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ
    l d.dmem)
    (htls : TlsScratch σ T sc.tbs sc.off l d.dmem) (hidle : 2 ≤ T → PoolIdle pool wp T d.dmem)
    (hstat : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
    InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (m0.dmem.get? q).isSome → d.dmem.get? q = m0.dmem.get? q)
    (hs : SameOutside m0.dmem d.dmem fun q ↦ DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨
    InRange it 1 q ∨ InRegions fr q ∨
      Ex q) : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d := by
  have hblk : ∀ b, b ∈ sc.blocks T ↔ ∃ i < T, b = lineBlock (sc.lines i) := fun b ↦
    ⟨fun hb ↦ let ⟨i, hi, he⟩ := List.mem_map.1 hb; ⟨i, List.mem_range.1 hi, he.symm⟩,
      fun ⟨i, hi, he⟩ ↦ List.mem_map.2 ⟨i, List.mem_range.2 hi, he.symm⟩⟩
  have hready : PoolAtStart cold σ T pool wp cell { sc with lines := l } d.dmem := by
    cases cold with
    | some n => exact noPool_same h.2.2.2.2.1 htls hstat
    | none =>
    have E := BuildPreAt.entryOk h (v := (gPowersVtableLabel, gPowersTrampoline)) List.mem_cons_self
    have ed := entryM_dmem m0
    generalize entryM m0 = mE at E ed
    exact poolReady_of_since E (fun hT ↦ by rw [ed]; exact L hT) hth
      (fun b hb h1 h2 ↦ hlive b hb (fun hx ↦ let ⟨i, hi, he⟩ := (hblk b).1 hx; h1 i hi he) fun hx ↦ h2 (hsub b hx)) htls
          hidle
      fun q hq hm ↦ by rw [ed] at hm ⊢; exact hstat q hq hm
  have up : ∀ {q}, LooseF σ0 T sc fr m0 q → RtMem σ0 T sc.lines m0.dmem q ∨ InRegions a.taken q := fun hx ↦
      loose_mono hsub hx
  refine ⟨⟨hrt, fun b hb h1 h2 ↦ hlive b hb h1 fun hx ↦ h2 (hsub b hx), hready, fun q hq ↦ poolMem_thr (m := m0) hq.1
      (L hq.1) hq,
    fun i hi q hq ↦ up (hlines i hi q hq), fun b hb hb0 q hq ↦ up (hnew b hb hb0 q hq), fun q hq ↦
        ?_, hth⟩, hlive, hown, hlines, hnew, hhole, hk, L, hs,
    hsub, htab⟩
  rcases hown q hq with (h1 | h1 | ⟨i, hi, h1⟩) | ⟨b, hb, h1⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨_, List.mem_append_right _ ((hblk _).2 ⟨i, hi, rfl⟩), h1⟩)
  · exact .inr (.inr ⟨b, List.mem_append_left _ (hsub b hb), h1⟩)

/-- The workers' scratches at a later point. -/
theorem PastLAt.tls {it : BitVec 64} (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) :
    TlsScratch σ T sc.tbs sc.off l d.dmem :=
  P.rt.2.2.1.tls

/-- The pool between two dispatches. -/
theorem PastLAt.idle {it : BitVec 64} (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) (hT : 2 ≤ T) :
    PoolIdle pool wp T d.dmem :=
  PoolIdle.of_pre (P.rt.2.2.1.pre hT)

theorem PastLAt.threads {it : BitVec 64} (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) : SameThreads
    σ0 σ :=
    P.rt.2.2.2.2.2.2.2

/-- **`Past` is `PastL`** at the start's lines. -/
theorem PastAt.toL (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d) :
    PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines [] (fun _ ↦ False) σ d := by
  have hla := P.rt.1.2.1
  have tl : ∀ {r : BitVec 64 × Nat}, r ∈ a.taken → r ∈ σ.live := fun hr ↦ P.live _ (taken_live h hr)
  refine ⟨P.rt, fun b hb _ _ ↦ P.live b hb, fun q hq ↦ looseF_own (P.own q hq), fun i hi q hq ↦
      .inl (.inr (.inr ⟨i, hi, hq⟩)),
    fun b hb hn q hq ↦ ?_, P.hole, fun q hn hm ↦ ?_, P.since, fun q hq ↦ P.same q fun hx ↦
        hq (hx.imp_right fun hx ↦ hx.imp_right .inl),
    fun _ hb ↦ absurd hb List.not_mem_nil, fun _ h ↦ h.elim⟩
  · rcases P.rt.2.2.2.2.2.1 b hb hn q hq with hx | ⟨r, hr, hx⟩
    · exact .inl hx
    · exact (live_not_both hla hb (tl hr) (fun e ↦ hn (e ▸ taken_live h hr)) hq hx).elim
  · by_cases ht : InRegions a.taken q
    · obtain ⟨r, hr, hin⟩ := ht
      exact BarFix.mapped (hla.2.2 r (tl hr)).1 hin
    · exact P.kept q (fun hx ↦ hx.elim (fun hx ↦ hn (.inl hx)) ht) hm

/-- **`PastL` at the start's lines, with no block given back, is `Past`.** -/
theorem PastLAt.toPast (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 sc.lines []
        (fun _ ↦ False) σ d) : PastAt cold rt S σ0 T pool wp cell sc a it
    m0 σ d := by
  have hla := P.rt.1.2.1
  have ln : ∀ {i : Nat} {q : BitVec 64}, i < T → InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q →
      ¬ σ.own q := fun {i q} hi hin ho ↦ by
    have := hla.1 _ ((P.tls i hi).2.1 (line_pos hin)) _ hin
    rw [BarFix.at_off] at this
    exact this ho
  refine ⟨P.rt, fun b hb ↦ ?_, fun q hq ↦ ?_, P.hole, fun q hn hm ↦
      P.kept q (fun hx ↦ hn (loose_mono (fun _ hb ↦ absurd hb List.not_mem_nil) hx)) hm,
    P.since, fun q hq ↦ P.same q ?_⟩
  · rcases P.live_or hb with hx | hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      refine (P.tls i (List.mem_range.1 hi)).2.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_)
      have := (h.rtPre.2.2.1.2.2 _ hb).2.2.2.2.1
      simp only [lineBlock, h0, Nat.mul_zero, Nat.lt_irrefl] at this
    · exact absurd hx List.not_mem_nil
    · exact hx
  · rcases P.own q hq with (hx | hx | ⟨i, hi, hx⟩) | ⟨r, hr, -⟩
    · exact .inl hx
    · exact .inr hx
    · exact absurd hq (ln hi hx)
    · exact absurd hr List.not_mem_nil
  · rintro (hx | hx | hx | ⟨r, hr, -⟩ | hx)
    · exact hq (.inl hx)
    · exact hq (.inr (.inl hx))
    · exact hq (.inr (.inr hx))
    · exact absurd hr List.not_mem_nil
    · exact hx

/-! ## Across the fragment's own code -/

/-- **A static that a dispatch reads** is none of what code that dispatches may write. -/
theorem static_dispatch (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q) (hm : (m0.dmem.get? q).isSome) : ¬ DispatchMem S σ0 pool wp T sc m0
          q := by
  have hx := pool_byte h (.inl (.inr hq))
  rintro (hs | ho | hu | (hp | ⟨hT, hp⟩) | ⟨i, hi, hc | hl⟩ | ho | hu)
  · refine hx.2.1 ?_
    unfold scratch at hs
    unfold scratchRet
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  · exact hx.1 ho
  · exact unm_none hu hm
  · exact h.frame.sharedApart.1 q hp hq
  · obtain rfl := h.2.2.2.2.1.two hT
    have hy := h.2.2.2.2.1.2.2.1 hT q hp
    rcases hq with hq | hq | hq | hq
    · exact hy.2.2.1 (.inl hq)
    · exact hy.2.2.1 (.inr (.inl hq))
    · exact hy.2.2.1 (.inr (.inr hq))
    · exact hy.2.2.2 hq
  · exact hx.2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hc⟩
  · exact hx.2.2.2.2.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩
  · exact hx.1 ho
  · exact unm_none hu hm

/-- A byte that neither code that dispatches nor the fragment writes: data memory, none of the runtime's, of the
stack,
the frame and `IN_TASK`. -/
theorem off_dispatch (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it q : BitVec 64}
    (hq : ¬ (DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨ InRange it 1 q)) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange it 1 q := by
  have hm : (m0.dmem.get? q).isSome := by
    cases hc : m0.dmem.get? q with
    | some _ => rfl
    | none => exact absurd (.inl (.inr (.inr (.inl (by rw [hc]; rfl))))) hq
  refine ⟨hm, fun ho ↦ hq (.inl (.inr (.inl ho))), fun hs ↦ ?_, fun hf ↦ hq (.inr (.inl hf)), fun hi ↦
      hq (.inr (.inr hi))⟩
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

/-- What is not data memory at a later point is loose. -/
theorem PastLAt.none {it : BitVec 64} (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {q : BitVec 64}
    (hn : (d.dmem.get? q).isNone) :
    LooseF σ0 T sc fr m0 q := Classical.byContradiction fun hx ↦ by
  cases hc : m0.dmem.get? q with
  | none => exact hx (.inl (.inr (.inl (by rw [hc]; rfl))))
  | some _ =>
    have := P.kept q hx (by rw [hc]; rfl)
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- A byte of the frame or of `IN_TASK` is data memory at the start and not loose. -/
theorem frame_firm (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S) {q : BitVec 64}
    (hq : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) : (m0.dmem.get? q).isSome ∧
    ¬ LooseA σ0 T sc a m0 q := by
  have hk : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
    rcases hq with hq | hq
    · exact ⟨(rspOf m0 - BitVec.ofNat 64 8, 2896), by simp [keptRegions, buildRegions], hq⟩
    · exact ⟨(tb + addrOf inTaskDtpoffLabel, 1), by simp [keptRegions, buildRegions], hq⟩
  exact ⟨(keep_off h hS hk).2.1, keep_loose h hS hk⟩

/-- A byte of the callees' stack is data memory at the start and not loose. -/
theorem stack_firm (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : scratchRet m0 S q) :
    (m0.dmem.get? q).isSome ∧ ¬ LooseA σ0 T sc a m0 q := by
  have hstk := h.rtPre.1
  have hm := BarFix.mapped hstk.2.2 hq
  refine ⟨hm, ?_⟩
  rintro ((h1 | h1 | ⟨j, hj, h1⟩) | ⟨b, hb, h1⟩)
  · exact h.rtPre.2.2.2.1 q hq h1
  · exact unm_none h1 hm
  · exact h.frame.stackScratch hq ⟨_, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_of_mem _
      List.mem_cons_self⟩, h1⟩
  · exact Fragment.not_scratchRet_of_offStack hstk
      (h.entry (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))).1 h1 hq

/-- **From one point of the fragment to a later one, without a dispatch.** -/
theorem PastLAt.step (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (hit : it = tb + addrOf inTaskDtpoffLabel)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) (hsub : ∀ b ∈ fr2, b ∈ a.taken)
    (hfr : ∀ b ∈ fr, b ∈ fr2) (hEx : ∀ q, Ex q → Ex2 q) (htab : ∀ q, Ex2 q → TabB q) (hrt : RtAt rt σ2 d2.dmem)
    (hlive : ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∉ fr2 → b ∈ σ2.live) (hll : ∀ i < T, 0 < (l i).2 →
    lineBlock (l i) ∈ σ2.live)
    (hown : ∀ q, σ2.own q → LooseF σ0 T sc fr2 m0 q)
    (hnew : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → LooseF σ0 T sc fr2 m0 q) (hth : SameThreads σ σ2)
    (hhole : HoleKept d d2)
    (hk : KeptOff (LooseF σ0 T sc fr2 m0) d.dmem d2.dmem)
    (hs : ∀ q, (m0.dmem.get? q).isSome → ¬ LooseF σ0 T sc fr2 m0 q → ¬ scratchRet m0 S q → ¬ Fragment.InFrag m0 2888 q →
    ¬ InRange it 1 q →
      ¬ Ex2 q → d2.dmem.get? q = d.dmem.get? q) :
    PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr2 Ex2 σ2 d2 := by
  subst hit
  have hth0 : SameThreads σ0 σ2 := ⟨hth.1.trans P.threads.1, hth.2.trans P.threads.2⟩
  have up : ∀ {q}, LooseF σ0 T sc fr m0 q → LooseF σ0 T sc fr2 m0 q := loose_mono hfr
  have ta : ∀ {q}, LooseF σ0 T sc fr2 m0 q → LooseA σ0 T sc a m0 q := loose_mono hsub
  have hk0 : KeptOff (LooseF σ0 T sc fr2 m0) m0.dmem d2.dmem := fun q hn hm ↦
      hk q hn (P.kept q (fun hx ↦ hn (up hx)) hm)
  have hkA : KeptOff (LooseA σ0 T sc a m0) m0.dmem d2.dmem := fun q hn hm ↦ hk0 q (fun hx ↦ hn (ta hx)) hm
  have pb : ∀ {q}, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → (m0.dmem.get? q).isSome → d2.dmem.get? q = d.dmem.get?
      q := fun hq hm ↦
    have hb := pool_byte h hq
    have hf := pool_firm h hq hm
    hs _ hm (fun hx ↦ hf.1 (ta hx)) hb.2.1 hb.2.2.1 hb.2.2.2.1 fun hx ↦ hf.2 (htab _ hx)
  have pm : ∀ {q}, 2 ≤ T → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → d2.dmem.get? q = d.dmem.get? q := fun hT hq ↦
      pb hq (pool_mapped h hT hq)
  have L : 2 ≤ T → CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ2 l d2.dmem := fun hT ↦
    CallSince.at_end (CallSince.step_to (P.since hT) hkA
      (h.2.2.2.2.1.pre hT).pool.2.2.2.2.2.2.2.2.2.2.1 (fun q hq ↦ pm hT (.inl (.inl ⟨hT, hq.elim
          (fun hq ↦ .inl (BarFix.sub hq (show poolWorkers + 8 ≤ poolBytes by decide) (by decide))) fun hq ↦
              .inr (.inl hq)⟩))) fun q ⟨i, _, hi, hx⟩ ↦ pm hT (.inr (.inl ⟨i, hi, .inr (by
                rw [← (h.2.2.2.2.1.tls i hi).2.2.2.2.1]; exact hx)⟩)))
      (fun q hq ↦ ta (hown q hq)) (fun w hw q hq ↦ ta (up (P.lines w hw q hq))) hth0
  have htls : TlsScratch σ2 T sc.tbs sc.off l d2.dmem := fun i hi ↦ by
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := P.tls i hi
    obtain ⟨-, -, -, -, u5, u6, -⟩ := lines0 h i hi
    have cb := fun {q} hq ↦ cell_byte h hi (q := q) hq
    have wf := fun {q} hq ↦ word_firm h hi (q := q) hq
    refine ⟨scratchAt_of t1 (fun q hq ↦ ?_) fun j hj ↦ ?_, hll i hi, t3, fun q hq ↦
        ⟨fun ho ↦ (wf (.inl hq)).2 (ta (hown q ho)), (t4 q hq).2⟩,
      (congrFun hth0.1 i).trans u5, fun q hq ↦ ?_, fun q hq b hb hin ↦ ?_⟩
    · have hx : (∀ x, InRange (addrOf gPowTablesLabel) 56 x → ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes
        x) := fun x hx hc ↦
        h.scratchTables (T := T) ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hc⟩ hx
      exact hs q (cb hq).2.2.2.2 (fun hx ↦ (wf (.inl hq)).2 (ta hx)) (cb hq).2.1 (cb hq).2.2.1 (cb hq).2.2.2.1 fun he ↦
          hx q (htab q he) hq
    · have h0 : 0 < (l i).2 := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hj; exact absurd hj (Nat.not_lt_zero _)
      exact (hrt.2.1.2.2 _ (hll i hi h0)).1 j hj
    · exact ⟨hk0 q (fun hx ↦ (wf (.inr hq)).2 (ta hx)) (wf (.inr hq)).1, fun ho ↦ (wf (.inr hq)).2 (ta (hown q ho)),
        (u6 q hq).2.2⟩
    · by_cases h0 : b ∈ σ.live
      · exact t7 q hq b h0 hin
      · exact (wf hq).2 (ta (hnew b hb h0 q hin))
  refine .of_parts h hsub htab hrt hlive hown (fun i hi q hq ↦ up (P.lines i hi q hq)) (fun b hb hb0 q hq ↦ ?_) hth0
    (fun q hq hu ↦ hhole q hq (P.hole q hq hu)) hk0 L htls
    (fun hT ↦ (P.idle hT).of_agree fun i hi ↦ pm hT (.inl (.inl ⟨hT, .inl (inR _ hi)⟩))) (fun q hq hm ↦ ?_) fun q hq ↦
    ?_
  · by_cases hb1 : b ∈ σ.live
    · exact up (P.new b hb1 hb0 q hq)
    · exact hnew b hb hb1 q hq
  · have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    have hf := pool_firm h hb hm
    rw [pb hb hm]
    refine P.same q ?_
    rintro (hy | hy | hy | hy | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hf.1 (ta (.inr (let ⟨r, hr, hin⟩ := hy; ⟨r, hfr r hr, hin⟩)))
    · exact hf.2 (P.tab q hy)
  · obtain ⟨g1, g2, g3, g4, g5⟩ := off_dispatch h (it := tb + addrOf inTaskDtpoffLabel) (fun hx ↦
      hq (hx.elim .inl fun hx ↦ .inr (hx.elim .inl fun hx ↦ .inr (.inl hx))))
    have hfr' : ¬ InRegions fr q := fun ⟨r, hr, hin⟩ ↦ hq (.inr (.inr (.inr (.inl ⟨r, hfr r hr, hin⟩))))
    refine (hs q g1 (fun hx ↦ ?_) g3 g4 g5 fun hx ↦ hq (.inr (.inr (.inr (.inr hx))))).trans (P.same q fun hx ↦ hq ?_)
    · rcases hx with (hx | hx | ⟨i, hi, hx⟩) | hx
      · exact g2 hx
      · exact unm_none hx g1
      · exact hq (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))))
      · exact hq (.inr (.inr (.inr (.inl hx))))
    · rcases hx with hx | hx | hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact (hfr' hx).elim
      · exact .inr (.inr (.inr (.inr (hEx q hx))))

/-- A frame byte is none of the runtime's and of the GOT's, and is data memory. -/
theorem PastLAt.inFrag (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {q : BitVec 64} (hq : Fragment.InFrag m0 2888 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome := by
  have hf := frame_firm h hS (.inl hq)
  have nl : ¬ LooseF σ0 T sc fr m0 q := fun hx ↦ hf.2 (loose_mono P.sub hx)
  exact ⟨fun ho ↦ nl (P.own q ho), fun x hx i hi hin ↦ h.frame.gotApart x hx i hi (BarFix.one hin ▸ hq),
      P.kept q nl hf.1⟩

/-- `IN_TASK`'s byte likewise. -/
theorem PastLAt.inTask (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {q : BitVec 64}
    (hq : InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome := by
  have hf := frame_firm h hS (.inr hq)
  have nl : ¬ LooseF σ0 T sc fr m0 q := fun hx ↦ hf.2 (loose_mono P.sub hx)
  exact ⟨fun ho ↦ nl (P.own q ho), gotApart_byte (h.read (List.mem_append_right _ List.mem_cons_self)).2.2.1 hq,
      P.kept q nl hf.1⟩

/-- **Across writes** in `W`: data memory, none of the runtime's bytes and no GOT slot's, and each in the frame, in
`IN_TASK`, in `Ex2` or loose. -/
theorem PastLAt.write (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) (hEx : ∀ q,
        Ex q → Ex2 q)
    (htab : ∀ q, Ex2 q → TabB q)
    (hk : Kept d.dmem d1.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d1.dmem W)
    (hW : ∀ q, W q → ¬ σ.own q ∧ GotApart q 1 ∧ (d.dmem.get? q).isSome ∧
      (Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ LooseF σ0 T sc fr m0 q ∨ Ex2 q)) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex2 σ d1 := by
  refine P.step h rfl P.sub (fun _ h ↦ h) hEx htab (ProverX64V3Clmul.Runtime.RtAt.of_same P.rt.1 hk hs (fun q hq ↦
      (hW q hq).1) fun x hx i hi hq ↦
      (hW _ hq).2.1 x hx i hi (BarFix.self _)) P.live (fun i hi h0 ↦ (P.tls i hi).2.1 h0) P.own (fun b hb hn ↦
          absurd hb hn) ⟨rfl, rfl⟩
    (fun q _ hn ↦ ?_) (fun q _ hm ↦ hk q hm) fun q hm hn _ hf hi he ↦ hs q fun hw ↦ ?_
  · rw [hs q fun hw ↦ ?_]
    · exact hn
    · have := (hW q hw).2.2.1
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  · rcases (hW q hw).2.2.2 with h1 | h1 | h1 | h1
    · exact hf h1
    · exact hi h1
    · exact hn h1
    · exact he h1

/-- **Across a call into the runtime**, entered at the frame's base with `Sr + 8 ≤ S` bytes. The caller gives it `G`:
frame bytes and loose bytes (those of the blocks `fr2` that it gives back among them, `Rel`), which it can unmap. -/
theorem PastLAt.call (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d1) (hsub : ∀ b ∈ fr2,
        b ∈
    a.taken)
    (hfr : ∀ b ∈ fr, b ∈ fr2) (hSr : Sr + 8 ≤ S) (hrsp : rspOf d1 = Fragment.fragBase m0)
    {G Rel : BitVec 64 → Prop} (hpost : RtPostRel rt Sr σ σ2 G Rel d1 d2) (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨
    LooseF σ0 T sc fr2 m0 q)
    (hRel : ∀ q, Rel q → LooseF σ0 T sc fr2 m0 q) (hng : ∀ q, σ2.own q → σ.own q ∨ (d1.dmem.get? q).isNone ∨
    LooseF σ0 T sc fr2 m0 q)
    (hl : ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∉ fr2 → b ∈ σ2.live) (hll : ∀ i < T, 0 < (l i).2 →
    lineBlock (l i) ∈ σ2.live)
    (hn : ∀ b ∈ σ2.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ LooseF σ0 T sc fr2 m0
    q) (hh : HoleKept d1 d2) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr2 Ex σ2 d2 := by
  obtain ⟨⟨-, hk⟩, hinv, hla, hso, -, hgs, hth⟩ := hpost
  have up : ∀ {q}, LooseF σ0 T sc fr m0 q → LooseF σ0 T sc fr2 m0 q := loose_mono hfr
  have src : ∀ {q}, σ.own q ∨ (d1.dmem.get? q).isNone ∨ LooseF σ0 T sc fr2 m0 q → LooseF σ0 T sc fr2 m0 q := fun hx ↦
    hx.elim (fun hx ↦ up (P.own _ hx)) fun hx ↦ hx.elim (fun hx ↦ up (P.none hx)) id
  refine P.step h rfl hsub hfr (fun _ h ↦ h) P.tab ⟨hinv, hla, hgs⟩ hl hll (fun q hq ↦ src (hng q hq))
      (fun b hb hb1 q hq ↦ src (hn b hb hb1 q hq))
    hth hh (fun q hx hm ↦ hk q (fun hy ↦ hx (hy.elim (fun hy ↦ up (P.own q hy)) (hRel q))) hm) fun q hm no hsc hf hi _ ↦
        hso q fun hx ↦ ?_
  rcases hx with h1 | h1 | h1 | h1
  · exact no (up (P.own q h1))
  · refine hsc (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp ?_)
    unfold scratch at h1
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · exact (hG q h1).elim hf no
  · exact no (up (P.none h1))

/-- **A callee's runtime precondition**, entered at the frame's base. -/
theorem PastLAt.pre (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) (hSr : Sr + 8 ≤ S)
        (hd : rspOf d = Fragment.fragBase m0) :
    RtPre rt Sr σ d := by
  have hst := h.rtPre.1
  have h8 := h.frame.1
  have hb := Fragment.fragBase_toNat (m := m0) h8
  have h1 := hst.1
  have h2 := hst.2.1
  have on : ∀ {q}, scratchRet d Sr q → scratchRet m0 S q := fun hq ↦ Fragment.callee_scratchRet hst hSr hd hq
  have firm : ∀ {q}, scratchRet d Sr q → ¬ LooseF σ0 T sc fr m0 q := fun hq hx ↦
      (stack_firm h (on hq)).2 (loose_mono P.sub hx)
  refine ⟨stackOk_of (by rw [hd, hb]; omega) (by rw [hd, hb]; omega) fun q hq ↦ P.kept q (firm hq)
      (stack_firm h (on hq)).1, P.rt.1.1, P.rt.1.2.1,
    fun q hq ho ↦ firm hq (P.own q ho), P.rt.1.2.2, fun x hx i hi hq ↦ h.rtPre.2.2.2.2.2 x hx i hi (on hq)⟩

end

#guard_axioms ProverAsm.Layout.X64.Build.PastLAt.step
#guard_axioms ProverAsm.Layout.X64.Build.PastLAt.call

end ProverAsm.Layout.X64.Build
