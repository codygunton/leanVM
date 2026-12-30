module

public import ProverAsm.Layout.X64.Build.S2End
public import ProverAsm.Layout.X64.Build.PastL
public import ProverAsm.Layout.X64.Build.Front
public import ProverAsm.Layout.X64.Build.PastStep
public import ProverAsm.Layout.X64.Build.Front

/-!
# `split_stack` (S2): the steps' kit (x86-64)

From `c339` on a cut of the build has the dispatch's regions `rsD` and more past them, each the memory of a block
handed out along the
fragment, or read-only. `AtP … A X g st` is the machine at such a cut `A` with the facts `X` of the ghosts, the
runtime's state and the memory;
all cuts have the start's ghosts, `g_powers`' words and `Past` (`PA`).

- `FreshB`, `Blk`, `Blks`: a block of some byte handed out along the fragment; apart from `g_powers`' buffer and
8-aligned; pairwise apart.
- `walkP`: the facts across a walk that writes the frame, `IN_TASK` and such blocks.
- `edgeP`: an edge between two cuts.
- `callEffP`, `allocP`, `freeP`: a call into the runtime, an allocator's call, `free` of such a block.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## Blocks -/

/-- **Two distinct live blocks share no byte.** -/
theorem live_disj {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {x y : BitVec 64 × Nat} (hx : x ∈ σ.live)
    (hy : y ∈ σ.live) (hne : x ≠ y) {q : BitVec 64} (h1 : InRange x.1 x.2 q) (h2 : InRange y.1 y.2 q) : False :=
  Fragment.not_apart (hla.2.2 _ hx).2.1 (hla.2.2 _ hy).2.1 h1 h2 (live_apart hla.2.1 _ hx _ hy hne)

/-- `gbOf` reads ghosts 22 and 26 alone. -/
theorem gbOf_congr {g g' : Nat → BitVec 64} (h22 : g' 22 = g 22) (h26 : g' 26 = g 26) : gbOf g' = gbOf g := by
  unfold gbOf
  rw [h22, h26]

/-- `gbOf` in ghosts that agree below `n`, `26 < n`. -/
theorem gbOf_lt {g g' : Nat → BitVec 64} {n : Nat} (he : ∀ j < n, g' j = g j) (hn : 26 < n) : gbOf g' = gbOf g :=
  gbOf_congr (he 22 (by omega)) (he 26 (by omega))

/-- An empty `g_powers`' buffer is apart from every block. -/
theorem gbOf_zero {g : Nat → BitVec 64} (h0 : g 26 = 0) (x : BitVec 64 × Nat) : BlockApart x (gbOf g) := by
  intro q _ hq
  unfold gbOf at hq
  rw [h0] at hq
  exact absurd hq (by simp [InRange])

/-- **A block's address 8-aligned** when it has 8 bytes or more, as the allocators hand them out. -/
abbrev Al8 (x : BitVec 64 × Nat) : Prop := 8 ≤ x.2 → x.1.toNat % 8 = 0

/-- `malloc`'s alignment gives `Al8`. -/
theorem al8_malloc {p : BitVec 64} {n : Nat} (h : MallocAligned n p) : Al8 (p, n) := fun h8 => h 3 (by decide) h8

/-- A nonempty block apart from `g_powers`' buffer is not it, unless the buffer is empty. -/
theorem gbOf_ne {g : Nat → BitVec 64} {x : BitVec 64 × Nat} (h : BlockApart x (gbOf g)) (hx : 0 < x.2) :
    g 26 = 0 ∨ x ≠ (g 22, 8 * (g 26).toNat) := by
  by_cases h0 : g 26 = 0
  · exact .inl h0
  · refine .inr fun he => ?_
    rw [he] at h hx
    exact h _ (inR _ hx) (inR _ hx)

/-- **A block of some byte handed out along the fragment.** -/
def FreshB (σs σ : RtState) (m0 : MachineData) (x : BitVec 64 × Nat)
    (d : MachineData) : Prop := FreshK σs σ m0 x d ∧ 0 < x.2

/-- The blocks handed out along the fragment at `σ` in `d` and live at `σ'` are so at `σ'` in `d'`. -/
def KeepsB (σs : RtState) (m0 : MachineData) (σ σ' : RtState) (d d' : MachineData) : Prop :=
  ∀ b, FreshK σs σ m0 b d → b ∈ σ'.live → FreshK σs σ' m0 b d'

/-- **A block handed out along the fragment** (`FreshB`), apart from `g_powers`' buffer `gb`, 8-aligned (`Al8`). -/
def Blk (σs : RtState) (m0 : MachineData) (gb : BitVec 64 × Nat) (x : BitVec 64 × Nat) (σ : RtState)
    (d : MachineData) : Prop :=
  FreshB σs σ m0 x d ∧ BlockApart x gb ∧ Al8 x

/-- **Blocks pairwise apart**, each of some byte handed out along the fragment (`Blk`). -/
def Blks (σs : RtState) (m0 : MachineData) (gb : BitVec 64 × Nat) (L : List (BitVec 64 × Nat)) (σ : RtState)
    (d : MachineData) : Prop :=
  (∀ x ∈ L, 0 < x.2 → Blk σs m0 gb x σ d) ∧ L.Pairwise BlockApart

section
variable {σs σ σ' σ'' : RtState} {m0 d d' d'' : MachineData} {gb x : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)}

/-- Data memory at the live blocks keeps the blocks handed out. -/
theorem KeepsB.of_live (h : LiveApart σ' d'.dmem) : KeepsB σs m0 σ σ' d d' := fun b hf hb => freshK_step hf hb
    (h.2.2 b hb).1

theorem KeepsB.trans (h1 : KeepsB σs m0 σ σ' d d') (h2 : KeepsB σs m0 σ' σ'' d' d'') (hl : ∀ b ∈ σ.live, b ∈ σ'.live) :
    KeepsB σs m0 σ σ'' d d'' := fun b hf hb => h2 b (h1 b hf (hl _ hf.1)) hb

theorem Blk.keep (hb : Blk σs m0 gb x σ d) (hkb : KeepsB σs m0 σ σ' d d') (hl : x ∈ σ'.live) : Blk σs m0 gb x σ' d' :=
  ⟨⟨hkb _ hb.1.1 hl, hb.1.2⟩, hb.2⟩

theorem Blk.gbEq {gb' : BitVec 64 × Nat} (hb : Blk σs m0 gb x σ d) (he : gb' = gb) : Blk σs m0 gb' x σ d := he ▸ hb

theorem Blks.gbEq {gb' : BitVec 64 × Nat} (hb : Blks σs m0 gb L σ d) (he : gb' = gb) : Blks σs m0 gb' L σ d := he ▸ hb

/-- `Blks` across a step that keeps the live blocks and the blocks handed out. -/
theorem Blks.keep (hb : Blks σs m0 gb L σ d) (hkb : KeepsB σs m0 σ σ' d d') (hl : ∀ y ∈ σ.live,
    y ∈ σ'.live) : Blks σs m0 gb L σ' d' :=
  ⟨fun x hx hp => (hb.1 x hx hp).keep hkb (hl _ (hb.1 x hx hp).1.1.1), hb.2⟩

/-- **A new live block** apart from every other live one: `Blks` grows by it. -/
theorem Blks.snoc (hb : Blks σs m0 gb L σ d) (hla : LiveApart σ d.dmem) (hx : Blk σs m0 gb x σ d) (hne : ∀ y ∈ L,
    0 < y.2 → y ≠ x) :
    Blks σs m0 gb (L ++ [x]) σ d := by
  refine ⟨fun y hy hp => (List.mem_append.mp hy).elim (fun hy => hb.1 y hy hp) fun hy => ?_, ?_⟩
  · rw [List.mem_singleton.mp hy]
    exact hx
  · refine List.pairwise_append.mpr ⟨hb.2, List.pairwise_singleton _ _, fun y hy z hz q h1 h2 => ?_⟩
    rw [List.mem_singleton.mp hz] at h2
    have hp : 0 < y.2 := by
      obtain ⟨j, hj, -⟩ := inRange_eq h1
      omega
    exact live_disj hla (hb.1 y hy hp).1.1.1 hx.1.1.1 (hne y hy hp) h1 h2

/-- **A block a call hands out is apart from `g_powers`' buffer**: the buffer was live before the call, the block was
not, both are live after it. -/
theorem gb_apart_new {g : Nat → BitVec 64} (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22,
    8 * (g 26).toNat) d) (hkl : ∀ y ∈ σ.live, y ∈ σ'.live)
    (hla : LiveApart σ' d'.dmem) (hx : x ∈ σ'.live) (hnx : x ∉ σ.live) : BlockApart x (gbOf g) := by
  rcases hbuf with h0 | hf
  · exact gbOf_zero h0 x
  · intro q h1 h2
    exact live_disj hla hx (hkl _ hf.1) (fun he => hnx (he ▸ hf.1)) h1 h2

/-- **A new block `malloc` hands out** is none of the live blocks before it. -/
theorem handed_new {Sr : Nat} (hla : LiveApart σ d.dmem) {b : BitVec 64 × Nat} (hH : Handed Sr σ σ'
    (fun _ => False) d d' b.1 b.2)
    (hpos : 0 < b.2) : b ∉ σ.live := by
  intro hb
  rcases (hH.2.2 0 hpos).1 with ho | hu | hf
  · exact hla.1 b hb 0 hpos ho
  · have := (hla.2.2 b hb).1 0 hpos
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact hf

end

/-! ## The facts of a cut -/

section
variable [Host]

/-- **The facts of a cut of S2**: the start's ghosts, the thread's block, `TOPOLOGY`'s counts, `.LCPI325_0`'s place;
`g_powers`' words; and at one
state of the runtime `Past`, `g_powers`' buffer's block and `X`. -/
def PA (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat)
    (σs : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64)
        (d : MachineData) : Prop :=
  (PB k it m0 g d ∧ g 23 = tb ∧ (g 84).toNat + (g 85).toNat = threadsOf cold T ∧ g 87 = addrOf ".LCPI325_0") ∧
      Done g d (nOf g) ∧
    ∃ σ, PastAt cold rt S σs T pool wp cell sc a it m0 σ d ∧ (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) ∧
        X g σ d

/-- **At the cut `A`** with the facts `X`. -/
abbrev AtP (cold : Option Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (tb : BitVec 64)
    (m0 : MachineData) (A : Cut2) (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (g : Nat → BitVec 64)
        (st : MachineState) : Prop :=
  AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 A (PA X cold rt S σs T pool wp cell sc a k tb
      (tb + addrOf inTaskDtpoffLabel) m0) g st

/-- **At the cut `A`** with the facts `X`, the outer memory `Out`. -/
abbrev AtO (Out : BitVec 64 → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (k : Nat) (tb : BitVec 64) (m0 : MachineData) (A : Cut2) (X : (Nat → BitVec 64) → RtState → MachineData → Prop)
        (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  At2 k m0 8 Out (fun _ _ => False) A (PA X cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g
      st (rtRel (LooseA σs T sc a m0))

variable {rt₀ rt : Runtime} {S : Nat} {σs σ σ' : RtState} {T : Nat} {cold : Option Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {k : Nat}
  {tb it : BitVec 64} {m0 d d' : MachineData} {g g' : Nat → BitVec 64} {X X' : (Nat → BitVec 64) → RtState →
      MachineData → Prop}

/-- `PF`, the facts at `c339`, are `PA`'s. -/
theorem PA.of_front (h : PFAt cold rt S σs T pool wp cell sc a k tb it m0 g d) :
    PA (fun _ _ _ => True) cold rt S σs T pool wp cell sc a k tb it m0 g d := by
  obtain ⟨h1, h2, h3, h4, h5, σ, h6, h7⟩ := h
  exact ⟨⟨h1, h2, h3, h4⟩, h5, σ, h6, h7, trivial⟩

/-- **`PA` at a later point**, the ghosts below `88` kept. -/
theorem PA.move (hP : PA X cold rt S σs T pool wp cell sc a k tb it m0 g d) (he : ∀ j < 88, g' j = g j)
    (hdf : d'.df = d.df)
    (hD : Done g d' (nOf g)) (P : PastAt cold rt S σs T pool wp cell sc a it m0 σ' d')
    (hbuf : g 26 = 0 ∨ FreshK σs σ' m0 (g 22, 8 * (g 26).toNat) d') (hX : X' g' σ' d') :
    PA X' cold rt S σs T pool wp cell sc a k tb it m0 g' d' := by
  obtain ⟨⟨⟨hdf0, h18, h19, h56, hσ, h26⟩, h23, hT, h87⟩, -⟩ := hP
  have hn : nOf g' = nOf g := by unfold nOf; rw [he 26 (by omega)]
  refine ⟨⟨⟨hdf.trans hdf0, by rw [he 18 (by omega)]; exact h18, by rw [he 19 (by omega)]; exact h19,
    by rw [he 56 (by omega)]; exact h56, fun j h1 h2 => by rw [he j (by omega)]; exact hσ j h1 h2,
    by rw [he 26 (by omega), he 22 (by omega)]; exact h26⟩, by rw [he 23 (by omega)]; exact h23, by
                                                                 rw [he 84 (by omega), he 85 (by omega)]; exact hT,
    by rw [he 87 (by omega)]; exact h87⟩, ?_, σ', P, ?_, hX⟩
  · rw [hn]
    intro i hi
    rw [he 22 (by omega)]
    exact hD i hi
  · rw [he 22 (by omega), he 26 (by omega)]
    exact hbuf

/-- `PA`'s facts `X` give `PA`'s facts `X'` where each state's `X` gives its `X'`. -/
theorem PA.imp (hP : PA X cold rt S σs T pool wp cell sc a k tb it m0 g d) (hf : ∀ σ, X g σ d → X' g σ d) :
    PA X' cold rt S σs T pool wp cell sc a k tb it m0 g d := by
  obtain ⟨h1, h2, σ, h3, h4, h5⟩ := hP
  exact ⟨h1, h2, σ, h3, h4, hf σ h5⟩

end

/-- An edge's check bounds its writes. -/
theorem writes_of_edgeOk2 {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p S' lim = true) : writesWithin S' lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-! ## Bytes -/

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S Sr : Nat} {σs σ σ' : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 d d1 d2 : MachineData} {g : Nat → BitVec 64}

/-- What a byte of the start's regions is: none of the start's runtime's, data memory at the start, in no block of
`a.taken` and no scratch's line. -/
abbrev StartByte (σs : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ σs.own q ∧ (m0.dmem.get? q).isSome ∧ (∀ x ∈ a.taken, ¬ InRange x.1 x.2 q) ∧ ∀ x ∈ sc.blocks T, ¬ InRange x.1 x.2 q

/-- A byte below the frame that a callee can use. -/
abbrev Below (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop := InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q

/-- **A byte of the start's regions.** -/
theorem kept_start (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {q : BitVec 64}
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) : StartByte σs T sc a m0 q ∧ ¬ Below S m0
        q := by
  obtain ⟨h1, h2, h3⟩ := keep_off h hS8 hq
  have hl := keep_loose h hS8 hq
  refine ⟨⟨h1, h2, fun x hx hin => hl (.inr ⟨x, hx, hin⟩), fun x hx hin => ?_⟩, h3⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact hl (.inl (.inr (.inr ⟨i, List.mem_range.1 hi, hin⟩)))

/-- **A byte of a block handed out along the fragment** is none of the start's regions', and off the callees' stack.
-/
theorem fresh_byte (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {x : BitVec 64 × Nat} (hf : FreshK σs σ m0 x d)
    {q : BitVec 64} (hq : InRange x.1 x.2 q) :
    ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  have hs := hf.2.2.2.2 i hi
  have hstk := h.rtPre.1
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · exact hs.elim (h.rtPre.2.2.2.1 _ hx) fun hu => unm_none hu (BarFix.mapped hstk.2.2 hx)
  · by_cases h0 : σs.own (x.1 + BitVec.ofNat 64 i)
    · exact (h.frame.byte hx).1 h0
    · exact unm_none (hs.resolve_left h0) (h.frame.isSome hstk hS8 hx)
  · have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel,
      1)] :=
      List.mem_append_right _ List.mem_cons_self
    obtain ⟨l, hl, he⟩ := inRange_eq hx
    rw [he] at hs
    exact hs.elim ((h.read hIt).2.1 l hl) fun hu => unm_none hu (h.read_mapped hIt l hl)

omit [Kraken.Labels] in
theorem below_ret {q : BitVec 64} (hq : Below S m0 q) : scratchRet m0 S q := by
  unfold scratchRet
  unfold Below InRange at hq
  exact Nat.lt_of_lt_of_le hq (by omega)

omit [Kraken.Labels] in
/-- **`g_powers`' words stay** where memory keeps its bytes. -/
theorem done_agree (hD : Done g d (nOf g)) (hs : ∀ q, InRange (g 22) (8 *
    (g 26).toNat) q → d1.dmem.get? q = d.dmem.get? q) :
    Done g d1 (nOf g) := fun j hj =>
  (hD j hj).of_agree fun i hi => hs _ (by rw [add_ofNat_add]; exact inR _ (by unfold nOf at hj; omega))

/-- **A byte that the fragment's own code writes in S2**: the frame's, `IN_TASK`'s, or in a block handed out along the
fragment. -/
def Wr (σs σ : RtState) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData)
    (q : BitVec 64) : Prop :=
  Fragment.InFrag m0 2888 q ∨ InRange it 1 q ∨ ∃ b, Blk σs m0 (gbOf g) b σ d ∧ InRange b.1 b.2 q

/-- **The runtime, the blocks and `g_powers`' words across the fragment's own writes.** -/
theorem writeP (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hD : Done g d (nOf g))
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) (hk : Kept d.dmem d1.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d1.dmem W) (hW : ∀ q, W q → Wr σs σ (tb + addrOf inTaskDtpoffLabel) m0 g d q) :
    PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1 ∧ Done g d1 (nOf g) ∧
      (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d1) ∧ KeepsB σs m0 σ σ d d1 := by
  have P1 : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1 :=
      P.write h hk hs fun q hq => by
    rcases hW q hq with hf | hi | ⟨b, hb, hin⟩
    · have hx := P.inFrag h hS8 hf
      exact ⟨hx.1, hx.2.1, hx.2.2, .inl hf⟩
    · have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel,
        1)] :=
        List.mem_append_right _ List.mem_cons_self
      obtain ⟨-, hno, hga, -⟩ := h.read hIt
      obtain ⟨j, hj, rfl⟩ := inRange_eq hi
      have hm := h.read_mapped hIt j hj
      refine ⟨fun ho => (P.own _ ho).elim (hno j hj) fun hu => unm_none hu hm,
          fun l hl i' hi' hx => hga l hl i' hi' (BarFix.one hx ▸ hi), ?_,
        .inr (.inl hi)⟩
      cases hc : d.dmem.get? (tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 j) with
      | some _ => rfl
      | none => exact ((P.none h (by rw [hc]; rfl)).elim (hno j hj) fun hu => unm_none hu hm).elim
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hin
      have hf := hb.1.1
      exact ⟨P.rt.1.2.1.1 _ hf.1 i hi, fun l hl j hj hx => P.rt.1.2.2.2.1 _ hf.1 l hl j hj (BarFix.one hx ▸ hin),
          hf.2.2.1 i hi,
        .inr (.inr (hf.2.2.2.2 i hi))⟩
  have hkb : KeepsB σs m0 σ σ d d1 := .of_live P1.rt.1.2.1
  refine ⟨P1, done_agree hD fun q hq => hs q fun hw => ?_, hbuf.imp_right fun hf => hkb _ hf hf.1, hkb⟩
  rcases hbuf with h0 | hf
  · rw [h0] at hq
    exact absurd hq (by simp [InRange])
  · have hx := fresh_byte h (by omega) hf hq
    rcases hW q hw with hw | hw | ⟨b, hb, hin⟩
    · exact hx.2.1 hw
    · exact hx.2.2 hw
    · exact hb.2.1 q hin hq

/-- **The same across a call into the runtime**, entered at the frame's base with `Sr + 8 ≤ S` bytes: the caller gives
it frame bytes and blocks apart from `g_powers`' buffer (`G'`), which it can unmap. -/
theorem callP (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (P : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1) (hD : Done g d1 (nOf g))
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d1)
        (hrsp : rspOf d1 = Fragment.fragBase m0) {G Rel G' : BitVec 64 → Prop}
    (hpost : RtPostRel rt Sr σ σ' G Rel d1 d2) (hG : ∀ q, G q → Fragment.InFrag m0 2888 q ∨ G' q) (hRel : ∀ q,
        Rel q → G' q)
    (hG' : ∀ q, G' q → (σs.own q ∨ Unm m0 q) ∧ ¬ InRange (g 22) (8 * (g 26).toNat) q)
    (hng : ∀ q, σ'.own q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ G' q) (hl : ∀ b ∈ σs.live, b ∈ σ'.live)
    (hn : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d1.dmem.get? q).isNone ∨ G' q)
        (hh : HoleKept d1 d2)
    (hgb : g 26 = 0 ∨ (g 22, 8 * (g 26).toNat) ∈ σ'.live) :
    PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' d2 ∧ Done g d2 (nOf g) ∧
      (g 26 = 0 ∨ FreshK σs σ' m0 (g 22, 8 * (g 26).toNat) d2) ∧ KeepsB σs m0 σ σ' d1 d2 := by
  have P2 := P.call h hSr hrsp hpost (fun q hq => (hG q hq).imp_right fun hx => (hG' q hx).1) (fun q hq => (hG' q
      (hRel q hq)).1)
    (fun q hq => (hng q hq).imp_right fun hx => hx.imp_right fun hx => (hG' q hx).1) hl
    (fun b hb hb1 q hq => (hn b hb hb1 q hq).imp_right fun hx => hx.imp_right fun hx => (hG' q hx).1) hh
  have hkb : KeepsB σs m0 σ σ' d1 d2 := .of_live P2.rt.1.2.1
  refine ⟨P2, done_agree hD fun q hq => hpost.2.2.2.1 q fun hw => ?_, ?_, hkb⟩
  · rcases hbuf with h0 | hf
    · rw [h0] at hq
      exact absurd hq (by simp [InRange])
    · have hx := fresh_byte h (by omega) hf hq
      rcases hw with ho | hs | hg | hu
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        exact P.rt.1.2.1.1 _ hf.1 j hj ho
      · exact hx.1 (below_ret (Fragment.callee_scratch h.rtPre.1 hSr hrsp hs).1)
      · exact (hG q hg).elim hx.2.1 fun hg => (hG' q hg).2 hq
      · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        have := hf.2.2.1 j hj
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
  · rcases hbuf with h0 | hf
    · exact .inl h0
    · exact hgb.imp_right (hkb _ hf)

/-- **An outer memory that S2's cuts can use**: it has what the runtime can hand out, and the callees' stack. -/
structure OutOk (S : Nat) (σs : RtState) (m0 : MachineData) (Out : BitVec 64 → Prop) : Prop where
  own : ∀ q, σs.own q ∨ Unm m0 q → Out q
  stack : ∀ q, Below S m0 q → Out q

theorem outA_ok (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) :
    OutOk S σs m0 (OutA (tb + addrOf inTaskDtpoffLabel) m0) :=
  ⟨fun _ hq => outA_loose h hS8 (loose_own hq), fun _ hq hk => (keep_off h hS8 hk).2.2 hq⟩

/-- **A call into the runtime as a `CallEff`**: the regions of the cut are off the runtime's memory, the callee's
stack and the blocks `G'` given to it; the rest of what it is given is in the ranges `clim`. -/
theorem callEffP (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    {Out : BitVec 64 → Prop} (hO : OutOk S σs m0 Out)
    (P : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0)
    {G Rel G' : BitVec 64 → Prop} (hpost : RtPostRel rt Sr σ σ' G Rel d1 d2) {E : Env} {clim : List (Nat × Nat × Nat)}
    (hG : ∀ q, G q → InLim E clim q ∨ G' q) (hRel : ∀ q, Rel q → G' q) (hG' : ∀ q, G' q → σs.own q ∨ Unm m0 q)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ i < n,
        (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ Below S m0 (b + BitVec.ofNat 64 i) ∧ ¬ G' (b + BitVec.ofNat 64 i))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff E Out m0 B g' p clim
      (fun q => σ.own q ∨ scratch d1 Sr q ∨ G' q ∨ (d1.dmem.get? q).isNone) d1 d2 (rtRel (LooseA σs T sc a m0)) := by
  have hsc : ∀ q, scratch d1 Sr q → Below S m0 q := fun q hq => (Fragment.callee_scratch h.rtPre.1 hSr hrsp hq).1
  have src : ∀ {q}, σs.own q ∨ Unm m0 q → Out q ∨ Unm m0 q := fun {q} hx =>
    .inl (hO.own q hx)
  refine ⟨fun q hq => hpost.2.2.2.1 q fun hw => ?_, fun q hq => ?_, fun r b n hr i hi hx => ?_,
    (KeptOff.rel hpost.1.2).map_rt (f := fun R a => (σ.own a ∨ scratch d1 Sr a ∨ G' a ∨ (d1.dmem.get? a).isNone) ∧
        (R a ∨ Unm m0 a))
      fun q hx => ?_, hpost.1.1⟩
  · rcases hw with hw | hw | hw | hw
    · exact hq (.inr (.inl (.inl hw)))
    · exact hq (.inr (.inl (.inr (.inl hw))))
    · exact (hG q hw).elim (fun hw => hq (.inl hw)) fun hw => hq (.inr (.inl (.inr (.inr (.inl hw)))))
    · exact hq (.inr (.inl (.inr (.inr (.inr hw)))))
  · rcases hq with hq | hq | hq | hq
    · exact src (P.own q hq)
    · exact .inl (hO.stack q (hsc q hq))
    · exact src (hG' q hq)
    · exact src (P.none h hq)
  · obtain ⟨h1, h2, h3, h4⟩ := hreg r b n hr i hi
    rcases hx with hx | hx | hx | hx
    · exact h2 hx
    · exact h3 (hsc _ hx)
    · exact h4 hx
    · rw [Option.isNone_iff_eq_none.mp hx] at h1
      cases h1
  · rcases hx with hx | hx
    · exact ⟨.inl hx, .inl (loose_own (P.own q hx))⟩
    · exact ⟨.inr (.inr (.inl (hRel q hx))), .inl (loose_own (hG' q (hRel q hx)))⟩

end

/-! ## At a cut -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel : Option
      (BitVec 64 → Prop)}
  {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
  {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}

/-- **A byte of the dispatch's regions** at a cut that has them first is one of the start's regions. -/
theorem rsD_mem (hA : At2 k m0 8 Out H A P g st rel) {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest)
    (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h87 : g 87 = addrOf ".LCPI325_0") {r : Nat} (hr : r < rD) {b : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) := by
  have hrb' : (A.regions g)[r]? = some (b, n) := hrb
  by_cases h19 : r < 19
  · obtain ⟨x, hx, hin⟩ := s1_regionOf (rest := [(87, 16)] ++ rest) hA
      (by rw [hAr, rsD, List.append_assoc]) hAl hg h19 hrb' hi
    exact ⟨x, List.mem_append_left _ hx, hin⟩
  · obtain rfl : r = 19 := by have : rD = 20 := rfl; omega
    rw [Cut.regions_get, hAr] at hrb'
    have hrb' : some (g 87, 16) = some (b, n) := hrb'
    rw [h87] at hrb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb')
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, inR _ hi⟩

/-- **The regions past the dispatch's are off the runtime's memory and the callees' stack.** -/
def ExtraOff (S : Nat) (m0 : MachineData) (env : Env) (σ : RtState) : Prop :=
  ∀ r, rD ≤ r → ∀ b n, env.regions[r]? = some (b, n) → ∀ i < n,
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ Below S m0 (b + BitVec.ofNat 64 i)

/-- **A byte of a cut's regions** is none of the runtime's, and off the callees' stack. -/
theorem regs_off (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel)
    {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h87 : g 87 = addrOf ".LCPI325_0") {σ : RtState} {d : MachineData}
    (hP : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d)
    (hx : ExtraOff S m0 (A.envAt k g st.data) σ)
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {j : Nat} (hj : j < n) :
    ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ¬ Below S m0 (b + BitVec.ofNat 64 j) := by
  by_cases hr : r < rD
  · obtain ⟨⟨h1, h2, -⟩, h3⟩ := kept_start h hS8 (rsD_mem hA hAr hAl hg h87 hr hrb hj)
    exact ⟨fun ho => (hP.own _ ho).elim h1 fun hu => unm_none hu h2, h3⟩
  · exact hx r (by omega) b n hrb j hj

/-- A cut reached with the outer memory and the unmapped bytes as its own. -/
theorem atP_of
    (h2 : At2 k m0 8 Out (fun _ q => Out q ∨ Unm m0 q) A P g st rel) :
    At2 k m0 8 Out (fun _ _ => False) A P g st rel := by
  refine ⟨h2.pc, h2.fixed, h2.wf, h2.m, h2.kept, h2.frame.mono fun a ha => ?_, h2.outer, h2.born, h2.p⟩
  rcases ha with h1 | (h1 | h1) | h1 | h1
  · exact .inl h1
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))

/-- **An edge between two cuts**: the target's regions from `p` on `Fresh2`, its aliases and bounds past the
dispatch's, `X` to `X'` across the walk. The walk writes only the frame, `IN_TASK` and blocks handed out along the
fragment (`hW`). -/
theorem edgeP (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {rA rB : List (Nat × Nat)}
    {ax : List (Sym × Nat × Int)} {bx : List (Sym × Nat)} (hAr : A.rs = rsD ++ rA)
        (hAa : A.aliases.lookup inTaskS = some (4, 0))
    (hBr : B.rs = rsD ++ rB) (hBb : B.bounds = boundsD ++ bx) (hBa : B.aliases = aliasD ++ ax)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st) (hm : Match (A.envAt k g st.data) S' st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σl : List (Nat × Sym)} (hσ : ∀ q ∈ σl, 93 ≤ q.1) {p : Nat}
    (hok : edgeOk2 σl A B p S' (limS2 A) = true)
    (hW : ∀ σ, X g σ st.data → ∀ q, InLim (A.envAt k g st.data) (limS2 A) q → Wr σs σ
        (tb + addrOf inTaskDtpoffLabel) m0 g st.data q)
    (hc : ∀ q, InLim (A.envAt k g st.data) (A.dirty ++ limS2 A) q → InLim (B.envAt k (gOf σl
        (A.envAt k g st.data)) st1.data) B.dirty q ∨
      Out q ∨ Unm m0 q)
    (hfr : Fresh2 m0 st1.data Out B (gOf σl (A.envAt k g st.data)) p)
    (hax : ∀ q ∈ ax, q.1.eval (B.envAt k (gOf σl (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σl (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbx : ∀ q ∈ bx, (q.1.eval (B.envAt k (gOf σl (A.envAt k g st.data)) st1.data)).toNat < q.2)
    (hX : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
      KeepsB σs m0 σ σ st.data st1.data → Kept st.data.dmem st1.data.dmem → X' (gOf σl
          (A.envAt k g st.data)) σ st1.data) :
    AtO Out cold rt S σs T pool wp cell sc a k tb m0 B X' (gOf σl (A.envAt k g st.data)) st1 := by
  obtain ⟨⟨hB, -, -, h87⟩, hD, σ, hr, hbuf, hx⟩ := id hA.p
  have he : ∀ j < 93, gOf σl (A.envAt k g st.data) j = g j := fun j hj => gOf_low hσ _ hj
  have h87' := (he 87 (by omega)).trans h87
  have hB0 : B.rs[0]? = some (17, 2896) := by rw [hBr]; rfl
  have hBl : B.rs[rLcpi0]? = some (87, 16) := by rw [hBr]; rfl
  have hk := hm.kept_ro hA.wf
  obtain ⟨P1, hD1, hbuf1, hkb⟩ := writeP h hS8 hr hD hbuf hk (hm.sameOutside_within hA.wf (writes_of_edgeOk2 hok))
      (hW σ hx)
  refine atP_of (hA.next (H' := fun _ q => Out q ∨ Unm m0 q) hm hpc hok hfr (fun q hq => ?_)
    (fun q hq => ?_) (fun q hq => hc q (hq.resolve_right id)) (hA.p.move (fun j hj => he j
        (by omega)) hm.df hD1 P1 hbuf1 (hX σ P1 hx hkb hk)))
  · rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact aliasD_at hA hAr hAa hBr (fun j hj => he j (by omega)) h87' _ q hq
    · exact hax q hq
  · rw [hBb] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact boundsD_at (B := { B with bounds := boundsD }) h hA hB0 hBl rfl (he 17 (by omega)) h87' st1.data q hq
    · exact hbx q hq

end

end

end ProverAsm.Layout.X64.Build
