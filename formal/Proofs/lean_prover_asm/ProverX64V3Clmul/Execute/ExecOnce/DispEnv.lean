module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Heavy
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# The pool's environment of a run that dispatches (x86-64)

`DispatchEnv`: the pool on `T` threads, not set up yet or ready, for a function that dispatches several times and may be
the one that sets the pool up. Its state is read from the runtime's state and the memory (the threads' blocks of
thread-local storage and their records are `RtState`'s), so one environment serves the whole run, and the next run.

`DispatchEnv.Next`: what a run leaves, from the runtime `σ` and the machine `m` to `σ'` and `m'`, the caller's old
blocks `bl` replaced by `new`. It allows a setup in the run (new threads, blocks that the pool keeps) and a dispatch
that frees a scratch line. `Next.refl`, `Next.trans` and `Next.keep` compose a run from its steps.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **The pool's variables that no dispatch writes**, with the runtime at `σ`: `TOPOLOGY`, `GLOBAL_PANIC_COUNT` and the
dispatcher's `WORKER_ID`. They are writable data, so no read-only data of the image shares a byte with them. Two
read-only words may share theirs, so no contract keeps the image's constants off what the pool reads. -/
def PoolVars [Kraken.Labels] (σ : RtState) (q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) 24 q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨
    InRange (σ.tls 0 + addrOf workerIdDtpoffLabel) 8 q

/-- The dispatcher's thread stays, and so do they. -/
theorem PoolVars.congr [Kraken.Labels] {σ σ' : RtState} (h : σ'.tls 0 = σ.tls 0) {q : BitVec 64} :
    PoolVars σ' q ↔ PoolVars σ q := by
  unfold PoolVars
  rw [h]

/-- **The pool's environment**:
- `Ok σ m T`: the pool on `T` threads, not set up or ready, the caller no pool task, no thread panicking;
- `reads`: the bytes `Ok` depends on. Bytes that nothing writes (vtables, TLS descriptors) are not among them: the
  caller states those itself;
- `writes`: the bytes a dispatch or a setup writes, the runtime's and unmapped memory aside;
- `late`: the thread-local storage of the workers that the setup started, none while the pool is not set up
  (`late_uninit`); it is the same after a step as in `keep` (`late_frame`);
- `needs`: the live blocks `Ok` names; `line`: those among them that a dispatch may free (a worker's scratch line);
  `writes_reads`: what is written is read or in a line;
- `keep`: `Ok` after a step that keeps the threads, what `Ok` reads and the blocks it needs, the runtime owning none
  of what it reads, no new block on it; `frame`: the other four are the same after such a step;
- `topo`: `parallel::num_threads()`, which the code reads inline, its bytes among what `Ok` reads;
  `poolReads`: so are `POOL`'s `Once` word's. -/
structure DispatchEnv [Kraken.Labels] where
  Ok : RtState → MachineData → Nat → Prop
  reads : RtState → MachineData → BitVec 64 → Prop
  writes : RtState → MachineData → BitVec 64 → Prop
  needs : RtState → MachineData → Region → Prop
  line : RtState → MachineData → Region → Prop
  late : RtState → MachineData → BitVec 64 → Prop
  one_le : ∀ σ m T, Ok σ m T → 1 ≤ T
  needs_live : ∀ σ m T b, Ok σ m T → needs σ m b → b ∈ σ.live
  line_needs : ∀ σ m b, line σ m b → needs σ m b
  line_writes : ∀ σ m b q, line σ m b → InRange b.1 b.2 q → writes σ m q
  writes_reads : ∀ σ m q, writes σ m q → reads σ m q ∨ ∃ b, line σ m b ∧ InRange b.1 b.2 q
  reads_own : ∀ σ m T q, Ok σ m T → reads σ m q → ¬ σ.own q ∧ (m.dmem.get? q).isSome
  keep : ∀ σ σ' m m' T, Ok σ m T → SameThreads σ σ' → LiveApart σ' m'.dmem →
    (∀ q, reads σ m q → m'.dmem.get? q = m.dmem.get? q) → (∀ b, needs σ m b → b ∈ σ'.live) →
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, reads σ m q → ¬ InRange b.1 b.2 q) →
    (∀ q, reads σ m q → ¬ σ'.own q) → Ok σ' m' T
  frame : ∀ σ σ' m m' T, Ok σ m T → SameThreads σ σ' →
    (∀ q, reads σ m q → m'.dmem.get? q = m.dmem.get? q) →
    (∀ q, (reads σ' m' q ↔ reads σ m q) ∧ (writes σ' m' q ↔ writes σ m q)) ∧
      ∀ b, (needs σ' m' b ↔ needs σ m b) ∧ (line σ' m' b ↔ line σ m b)
  late_uninit : ∀ σ m q, late σ m q → ¬ PoolUninit m.dmem
  late_frame : ∀ σ σ' m m' T, Ok σ m T → SameThreads σ σ' →
    (∀ q, reads σ m q → m'.dmem.get? q = m.dmem.get? q) → ∀ q, late σ' m' q → late σ m q
  topo : ∀ σ m T, Ok σ m T → TopologyAt T m.dmem
  topoReads : ∀ σ m T, Ok σ m T → ∀ i < topoBytes, reads σ m (addrOf topologyLabel + BitVec.ofNat 64 i)
  poolReads : ∀ σ m T, Ok σ m T → ∀ i < 4, reads σ m (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i)

namespace DispatchEnv

variable [Kraken.Labels]

/-- The caller's old blocks `bl` and the lines a dispatch may free. -/
def Old (E : DispatchEnv) (σ : RtState) (m : MachineData) (bl : List Region) (q : BitVec 64) : Prop :=
  InRegions bl q ∨ ∃ b, E.line σ m b ∧ InRange b.1 b.2 q

/-- **Where new memory of a run comes from**: the runtime's bytes, unmapped ones, and those of `Old`. -/
def Src (E : DispatchEnv) (σ : RtState) (m : MachineData) (bl : List Region) (q : BitVec 64) : Prop :=
  σ.own q ∨ (m.dmem.get? q).isNone ∨ E.Old σ m bl q

/-- **What a run leaves**, from the runtime `σ` and the machine `m` to `σ'` and `m'`, on `T` threads, given the blocks
`bl` and leaving `new`:
- `ok`, `tls0`, `stays`: the pool for the next dispatch; the dispatcher's thread is the same, and a pool that is set up
  stays so, on the same threads;
- `reads`, `writes`, `needs`, `line`, `own`: what the environment and the runtime have more comes from `Src`;
- `late`: the workers' thread-local storage was theirs before, or the run set the pool up and took it from `Src`;
- `live`: the live blocks: `gone` are lines that a dispatch freed, `pn` the pool's new blocks (a setup's, what else it
  left live, regrown lines);
- `off`: the blocks `new` are none of the pool's, so the caller may free them. -/
structure Next (E : DispatchEnv) (T : Nat) (σ σ' : RtState) (m m' : MachineData) (bl new : List Region) : Prop where
  ok : E.Ok σ' m' T
  tls0 : σ'.tls 0 = σ.tls 0
  stays : ¬ PoolUninit m.dmem → SameThreads σ σ' ∧ ¬ PoolUninit m'.dmem
  reads : ∀ q, E.reads σ' m' q → E.reads σ m q ∨ E.Src σ m bl q
  writes : ∀ q, E.writes σ' m' q → E.writes σ m q ∨ E.Src σ m bl q
  needs : ∀ b, E.needs σ' m' b → E.needs σ m b ∨ ∀ q, InRange b.1 b.2 q → E.Src σ m bl q
  line : ∀ b, E.line σ' m' b →
    E.line σ m b ∨ ((b ∉ σ.live ∨ b ∈ bl) ∧ ∀ q, InRange b.1 b.2 q → E.Src σ m bl q)
  own : ∀ q, σ'.own q → E.Src σ m bl q
  late : ∀ q, E.late σ' m' q → E.late σ m q ∨ (PoolUninit m.dmem ∧ E.Src σ m bl q)
  live : ∃ gone pn : List Region, (∀ b ∈ gone, E.line σ m b) ∧ LiveSwap σ σ' (bl ++ gone) (new ++ pn) ∧
    (∀ b ∈ new ++ pn, b ∈ σ.live → b ∈ bl ++ gone) ∧
    ∀ b ∈ pn, b ∉ new ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → E.Src σ m bl q
  off : ∀ b ∈ new, ¬ E.needs σ' m' b ∧ ∀ q, E.reads σ' m' q → ¬ InRange b.1 b.2 q

end DispatchEnv

end

public section

variable [Kraken.Labels] {E : DispatchEnv} {σ σ' σ1 σ2 : RtState} {m m' m1 m2 : MachineData} {T : Nat}
  {bl mid new : List Region}

namespace DispatchEnv

/-- A block needed is no block of bytes the runtime owns or that are not data memory. -/
theorem not_needs (h : E.Ok σ m T) (hla : LiveApart σ m.dmem) {b : Region} (hb : 0 < b.2)
    (hs : ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) :
    ¬ E.needs σ m b := fun hn ↦ by
  have hl := E.needs_live _ _ _ _ h hn
  rcases hs 0 hb with ho | hu
  · exact hla.1 b hl 0 hb ho
  · have hm := (hla.2.2 b hl).1 0 hb
    rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm

/-- A block that the allocator hands out from the runtime's or unmapped memory holds no byte that `Ok` reads. -/
theorem fresh_ok (h : E.Ok σ m T) {b : Region} (hs : ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone) :
    ∀ q, E.reads σ m q → ¬ InRange b.1 b.2 q := fun q hq hin ↦ by
  obtain ⟨ho, hm⟩ := E.reads_own _ _ _ _ h hq
  rcases hs q hin with h1 | h1
  · exact ho h1
  · rw [Option.isNone_iff_eq_none.mp h1] at hm
    cases hm

namespace Next

/-- **The start of a run**: nothing done yet, the caller's blocks live and none of the pool's. -/
theorem refl (h : E.Ok σ m T) (hl : ∀ b ∈ bl, b ∈ σ.live)
    (hoff : ∀ b ∈ bl, ¬ E.needs σ m b ∧ ∀ q, E.reads σ m q → ¬ InRange b.1 b.2 q) : E.Next T σ σ m m bl bl where
  ok := h
  tls0 := rfl
  stays := fun hu ↦ ⟨⟨rfl, rfl⟩, hu⟩
  reads := fun _ ↦ .inl
  writes := fun _ ↦ .inl
  needs := fun _ ↦ .inl
  line := fun _ ↦ .inl
  own := fun _ ↦ .inl
  late := fun _ ↦ .inl
  live := by
    refine ⟨[], [], fun _ hb ↦ absurd hb List.not_mem_nil, fun b ↦ ?_, fun b hb _ ↦ hb,
      fun _ hb ↦ absurd hb List.not_mem_nil⟩
    rw [List.append_nil]
    by_cases hb : b ∈ bl
    · exact ⟨fun _ ↦ .inr hb, fun _ ↦ hl b hb⟩
    · exact ⟨fun h1 ↦ .inl ⟨h1, hb⟩, fun h1 ↦ h1.elim And.left fun h2 ↦ absurd h2 hb⟩
  off := hoff

/-- **A run that set the pool up** took its workers' thread-local storage from `Src`. -/
theorem late_src (h : E.Next T σ σ' m m' bl new) (hu : PoolUninit m.dmem) {q : BitVec 64} (hq : E.late σ' m' q) :
    E.Src σ m bl q :=
  (h.late q hq).elim (fun h ↦ absurd hu (E.late_uninit _ _ _ h)) And.right

/-- A source of the second step is one of the whole run: unmapped bytes at the middle were unmapped or the runtime's
(`hun`), the middle blocks' bytes come from `Src` (`hmid`). -/
theorem src (h : E.Next T σ σ1 m m1 bl mid)
    (hun : ∀ q, (m1.dmem.get? q).isNone → σ.own q ∨ (m.dmem.get? q).isNone)
    (hmid : ∀ b ∈ mid, ∀ q, InRange b.1 b.2 q → E.Src σ m bl q) {q : BitVec 64} (hq : E.Src σ1 m1 mid q) :
    E.Src σ m bl q := by
  rcases hq with hq | hq | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩
  · exact h.own q hq
  · exact (hun q hq).elim .inl fun hn ↦ .inr (.inl hn)
  · exact hmid b hb q hin
  · rcases h.line b hb with hl | ⟨-, hs⟩
    · exact .inr (.inr (.inr ⟨b, hl, hin⟩))
    · exact hs q hin

/-- **Two runs are one**: from `bl` to `mid`, then from `mid` to `new`. -/
theorem trans (h1 : E.Next T σ σ1 m m1 bl mid) (h2 : E.Next T σ1 σ2 m1 m2 mid new)
    (hun : ∀ q, (m1.dmem.get? q).isNone → σ.own q ∨ (m.dmem.get? q).isNone)
    (hmid : ∀ b ∈ mid, ∀ q, InRange b.1 b.2 q → E.Src σ m bl q) : E.Next T σ σ2 m m2 bl new := by
  classical
  have hsrc : ∀ {q}, E.Src σ1 m1 mid q → E.Src σ m bl q := fun hq ↦ h1.src hun hmid hq
  obtain ⟨g1, p1, hg1, hs1, hw1, hp1⟩ := h1.live
  obtain ⟨g2, p2, hg2, hs2, hw2, hp2⟩ := h2.live
  -- A block live at the start and not at the middle was given or a freed line.
  have back : ∀ b, b ∈ σ.live → b ∉ σ1.live → b ∈ bl ∨ E.line σ m b := fun b hb hn ↦ by
    refine Classical.byContradiction fun hx ↦ ?_
    rw [not_or] at hx
    refine hn ((hs1 b).mpr (.inl ⟨hb, fun hm ↦ ?_⟩))
    exact (List.mem_append.mp hm).elim hx.1 fun hg ↦ hx.2 (hg1 b hg)
  have mids : ∀ b ∈ mid, b ∈ σ.live → b ∈ bl ∨ E.line σ m b := fun b hb hl ↦
    (List.mem_append.mp (hw1 b (List.mem_append_left _ hb) hl)).imp_right (hg1 b)
  have hgone : ∀ b, b ∈ g1 ++ g2.filter (fun b ↦ decide (E.line σ m b)) ↔ b ∈ g1 ∨ (b ∈ g2 ∧ E.line σ m b) :=
    fun b ↦ by simp
  -- A line the second run freed, live at the start: given, or a line there.
  have g2back : ∀ b ∈ g2, b ∈ σ.live → b ∈ bl ∨ E.line σ m b := fun b hb hl ↦ by
    rcases h1.line b (hg2 b hb) with h | ⟨h | h, -⟩
    · exact .inr h
    · exact absurd hl h
    · exact .inl h
  -- Where a block the second run left was at the start.
  have was : ∀ b ∈ new ++ p2, b ∈ σ.live → b ∈ bl ++ (g1 ++ g2.filter fun b ↦ decide (E.line σ m b)) := by
    intro b hb hl
    rw [List.mem_append, hgone]
    by_cases h1l : b ∈ σ1.live
    · rcases List.mem_append.mp (hw2 b hb h1l) with hm | hg
      · exact (List.mem_append.mp (hw1 b (List.mem_append_left _ hm) hl)).imp_right .inl
      · exact (g2back b hg hl).imp_right fun h ↦ .inr ⟨hg, h⟩
    · refine Classical.byContradiction fun hx ↦ ?_
      rw [not_or, not_or] at hx
      exact h1l ((hs1 b).mpr (.inl ⟨hl, fun hm ↦ (List.mem_append.mp hm).elim hx.1 hx.2.1⟩))
  refine
    { ok := h2.ok
      tls0 := h2.tls0.trans h1.tls0
      stays := fun hu ↦ ?_
      reads := fun q hq ↦ ?_
      writes := fun q hq ↦ ?_
      needs := fun b hb ↦ ?_
      line := fun b hb ↦ ?_
      own := fun q hq ↦ hsrc (h2.own q hq)
      late := fun q hq ↦ (h2.late q hq).elim (h1.late q) fun ⟨hu, hs⟩ ↦
        .inr ⟨Classical.byContradiction fun hn ↦ (h1.stays hn).2 hu, hsrc hs⟩
      live := ⟨g1 ++ g2.filter fun b ↦ decide (E.line σ m b),
        (p1.filter fun b ↦ decide (b ∉ g2 ∧ b ∉ new)) ++ p2, fun b hb ↦ ?_, fun b ↦ ?_, fun b hb hl ↦ ?_,
        fun b hb ↦ ?_⟩
      off := h2.off }
  · obtain ⟨t1, u1⟩ := h1.stays hu
    obtain ⟨t2, u2⟩ := h2.stays u1
    exact ⟨⟨t2.1.trans t1.1, t2.2.trans t1.2⟩, u2⟩
  · rcases h2.reads q hq with h | h
    · exact h1.reads q h
    · exact .inr (hsrc h)
  · rcases h2.writes q hq with h | h
    · exact h1.writes q h
    · exact .inr (hsrc h)
  · rcases h2.needs b hb with h | h
    · exact h1.needs b h
    · exact .inr fun q hin ↦ hsrc (h q hin)
  · rcases h2.line b hb with h | ⟨h, hs⟩
    · exact h1.line b h
    · by_cases hl : b ∈ σ.live
      · have hx : b ∈ bl ∨ E.line σ m b := h.elim (back b hl) fun hm ↦ mids b hm hl
        exact hx.elim (fun hx ↦ .inr ⟨.inr hx, fun q hin ↦ hsrc (hs q hin)⟩) .inl
      · exact .inr ⟨.inl hl, fun q hin ↦ hsrc (hs q hin)⟩
  · exact ((hgone b).mp hb).elim (hg1 b) And.right
  · -- The live blocks.
    have h1b := hs1 b
    have h2b := hs2 b
    rw [List.mem_append, List.mem_append] at h1b h2b
    rw [List.mem_append, hgone, List.mem_append, List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hl
      rcases h2b.mp hl with ⟨hl1, hno⟩ | h | h
      · rw [not_or] at hno
        rcases h1b.mp hl1 with ⟨h0, hn0⟩ | h | h
        · rw [not_or] at hn0
          exact .inl ⟨h0, fun hx ↦ hx.elim hn0.1 fun hx ↦ hx.elim hn0.2 fun hx ↦ hno.2 hx.1⟩
        · exact absurd h hno.1
        · by_cases hN : b ∈ new
          · exact .inr (.inl hN)
          · exact .inr (.inr (.inl ⟨h, hno.2, hN⟩))
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
    · rintro (⟨h0, hn⟩ | h | ⟨h, hG, -⟩ | h)
      · rw [not_or, not_or] at hn
        refine h2b.mpr (.inl ⟨h1b.mpr (.inl ⟨h0, fun hx ↦ hx.elim hn.1 hn.2.1⟩), fun hx ↦ ?_⟩)
        rcases hx with hx | hx
        · exact (List.mem_append.mp (hw1 b (List.mem_append_left _ hx) h0)).elim hn.1 hn.2.1
        · exact (g2back b hx h0).elim hn.1 fun hL ↦ hn.2.2 ⟨hx, hL⟩
      · exact h2b.mpr (.inr (.inl h))
      · exact h2b.mpr (.inl ⟨h1b.mpr (.inr (.inr h)), fun hx ↦ hx.elim (hp1 b h).1 hG⟩)
      · exact h2b.mpr (.inr (.inr h))
  · rcases List.mem_append.mp hb with hb | hb
    · exact was b (List.mem_append_left _ hb) hl
    · rcases List.mem_append.mp hb with hb | hb
      · have := hw1 b (List.mem_append_right _ (List.mem_filter.mp hb).1) hl
        rw [List.mem_append] at this
        rw [List.mem_append, hgone]
        exact this.imp_right .inl
      · exact was b (List.mem_append_right _ hb) hl
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hb, hn⟩ := List.mem_filter.mp hb
      obtain ⟨-, hpos, hs⟩ := hp1 b hb
      exact ⟨(of_decide_eq_true hn).2, hpos, hs⟩
    · obtain ⟨hn, hpos, hs⟩ := hp2 b hb
      exact ⟨hn, hpos, fun q hin ↦ hsrc (hs q hin)⟩

/-- **A step with no setup and no line freed** (a call into the runtime, a walk's writes, a dispatch whose job keeps the
scratches), from `Ok`: the threads kept, the bytes `Ok` reads kept and not the runtime's after it, the blocks `bl` (none
of the pool's) replaced by `new`, whose bytes `Ok` does not read. -/
theorem keep (h : E.Ok σ m T) (hthr : SameThreads σ σ') (hla' : LiveApart σ' m'.dmem)
    (hag : ∀ q, E.reads σ m q → m'.dmem.get? q = m.dmem.get? q) (hown : ∀ q, σ'.own q → E.Src σ m bl q)
    (hro : ∀ q, E.reads σ m q → ¬ σ'.own q) (hswap : LiveSwap σ σ' bl new)
    (hwas : ∀ b ∈ new, b ∈ σ.live → b ∈ bl) (hbl : ∀ b ∈ bl, ¬ E.needs σ m b)
    (hnew : ∀ b ∈ new, ∀ q, E.reads σ m q → ¬ InRange b.1 b.2 q) :
    E.Next T σ σ' m m' bl new := by
  have hneeds : ∀ b, E.needs σ m b → b ∈ σ'.live := fun b hb ↦
    (hswap b).mpr (.inl ⟨E.needs_live _ _ _ _ h hb, fun hx ↦ hbl b hx hb⟩)
  have hok : E.Ok σ' m' T := E.keep σ σ' m m' T h hthr hla' hag hneeds
    (fun b hb hn ↦ ((hswap b).mp hb).elim (fun hx ↦ absurd hx.1 hn) (hnew b)) hro
  obtain ⟨hfb, hfr⟩ := E.frame σ σ' m m' T h hthr hag
  refine
    { ok := hok
      tls0 := congrFun hthr.1 0
      stays := fun hu ↦ ⟨hthr, fun hu' ↦ hu ?_⟩
      reads := fun q hq ↦ .inl ((hfb q).1.mp hq)
      writes := fun q hq ↦ .inl ((hfb q).2.mp hq)
      needs := fun b hb ↦ .inl ((hfr b).1.mp hb)
      line := fun b hb ↦ .inl ((hfr b).2.mp hb)
      own := hown
      late := fun q hq ↦ .inl (E.late_frame σ σ' m m' T h hthr hag q hq)
      live := ⟨[], [], fun _ hb ↦ absurd hb List.not_mem_nil, by simpa only [List.append_nil] using hswap,
        by simpa only [List.append_nil] using hwas, fun _ hb ↦ absurd hb List.not_mem_nil⟩
      off := fun b hb ↦ ⟨fun hn ↦ ?_, fun q hq ↦ hnew b hb q ((hfb q).1.mp hq)⟩ }
  · exact WordAt.of_agree hu' fun i hi ↦ (hag _ (E.poolReads _ _ _ h i hi)).symm
  · have hn0 := (hfr b).1.mp hn
    by_cases hl : b ∈ σ.live
    · exact hbl b (hwas b hb hl) hn0
    · exact hl (E.needs_live _ _ _ _ h hn0)

end Next

end DispatchEnv

end

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.DispatchEnv.Next.trans
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.DispatchEnv.Next.keep

end ProverX64V3Clmul.Execute.ExecOnce
