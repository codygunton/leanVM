module

public import ProverAsm.Runtime.EndState
public import ProverAsm.Runtime.Order

/-! # Jobs whose claims share nothing that one of them writes

`U` says whether the claims use their workers' scratches, `A` that no call of the job unmaps memory. `LocalJob`: claim `c` writes only its own bytes `W c`, its stack, its worker's scratch and the blocks it is handed, and
reads only these and `R c`; no claim on another range touches `W c`. Its code runs in at most `n c` segments, each step
within these bytes (the CONFINED walk), and establishes a fact `Q c bs` of what it wrote and of the blocks `bs` it kept.

`LocalJob.safe`: such a job is safe on the machine, and at the END every claim's fact holds and each new live block is a
claim's or a scratch line (`LocalPost`). This is the race-free route as a proved corollary, and it covers claims that keep
the blocks they allocate. -/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- Bytes of worker `w`'s scratch: its cell, and the blocks `tk` it holds. -/
def Scr (tbs : Nat → BitVec 64) (off w : Nat) (tk : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  InRange (scratchCell (tbs w) off) scratchCellBytes q ∨ InWords tk q

/-- `drain`'s entry with the memory that the machine starts from. -/
abbrev _root_.ProverAsm.Runtime.Disp.ent (D : Disp) : MachineData := { D.m with dmem := D.mem }

/-- **What such a job leaves**, from the entry `e` to the memory `M`: a tiling of the tasks, the blocks `gs c` that each claim kept, every claim's fact of them,
the runtime's step, the new live blocks (the claims' and the scratches' lines), the hole, and memory changed only in the
claims' bytes, the scratches, `X` and the memory blocks come from. Two claims keep no block in common. A job that does
not use its workers' scratches (`¬ U`) leaves the cells and the lines as they were; it can hold and write other blocks. -/
def LocalEnd [Kraken.Labels] (e : MachineData) (X : BitVec 64 → Prop) (D : Disp) (U A : Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost) (M : DataMem) : Prop :=
  ∃ (cs : List Claim) (gs : Claim → List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat),
    Tiles D.T D.first D.job.tasks cs ∧ (∀ c ∈ cs, Q c (gs c) M ∧
      ∀ b ∈ gs c, b ∈ γ.rt.live ∧ (∀ w < D.T, b ∉ lineTok (lines' w)) ∧ (b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w))) ∧
    (∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → ∀ b ∈ gs c, b ∉ gs c') ∧
    (¬ U → (∀ w < D.T, lines' w = D.lines w) ∧ ∀ w < D.T, ∀ q,
      InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → M.get? q = e.dmem.get? q) ∧
    RtStep D.rt D.T D.tbs D.off D.σ D.lines γ.rt lines' e { e with dmem := M } ∧
    NewLiveIn D.σ γ.rt D.T D.lines lines' (cs.flatMap gs) ∧ HoleKept e { e with dmem := M } ∧
    KeptOff (RtMem D.σ D.T D.lines e.dmem) e.dmem M ∧ (A → Kept e.dmem M) ∧
    SameOutside e.dmem M (fun q ↦ X q ∨ RtMem D.σ D.T D.lines e.dmem q ∨
      (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∨ ∃ c ∈ cs, W c q)

/-- `LocalEnd` at the machine's END, and in the real memory without the claims' stacks (`EndMem`). -/
abbrev LocalPost [Kraken.Labels] (D : Disp) := LocalEnd D.ent (fun q ↦ D.Stacks q ∨ D.Ctr q) D
abbrev LocalMid [Kraken.Labels] (D : Disp) :=
  LocalEnd D.m (fun q ↦ scratch D.m (D.S + drainFrame) q ∨ D.Ctr q ∨ Counts (reg D.m .rdi) q) D

/-- **What a `LocalJob` leaves when the site's wait is over**: `LocalEnd`, with the bytes that the pool's threads may write at a late start or while they wait
among those that may have changed, and the entries of the workers' array as `Woken` says. -/
def LocalReal [Kraken.Labels] (D : Disp) (U A : Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (γ : Ghost) (d : DataMem) : Prop :=
  LocalEnd D.m (fun q ↦ scratch D.m (D.S + drainFrame) q ∨ InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg D.m .rdi) q ∨ LateFree D.σ D.wp D.T D.tbs q) D U A W Q γ d ∧
    Woken D.T D.wp D.σ.thr D.m.dmem d

/-- The footprint of claim `c`. -/
def jWr (D : Disp) (U : Prop) (W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (q : BitVec 64) : Prop :=
  W c q ∨ scratchRet m0 D.S q ∨ (U ∧ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q) ∨
    ∃ b ∈ γ.tok c.worker, (U ∨ b ∉ lineTok (D.lines c.worker)) ∧ InRange b.1 b.2 q
def jRd (D : Disp) (U : Prop) (R W : Claim → BitVec 64 → Prop) (c : Claim) (m0 : MachineData) (γ : Ghost) (q : BitVec 64) : Prop :=
  R c q ∨ (D.idsOk ∧ InRange (D.idAt c.worker) 8 q) ∨ jWr D U W c m0 γ q

/-- **The end of a segment** of claim `c`, from its boundary `i` at `st` with the ghost state `γ`, the bytes `fr` freed, at
`st'`: the next boundary, and what the segment did: `bs` are the new blocks that it leaves live out of the worker's hands,
which only the last segment may, with the claim's fact `Q`. -/
def SegPost [Kraken.Labels] (D : Disp) (U A : Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) (c : Claim) (m0 : MachineData)
    (i : Nat) (γ : Ghost) (st : MachineState) (fr : BitVec 64 → Prop) (st' : MachineState) : Prop :=
  ∃ (γ' : Ghost) (bs : List (BitVec 64 × Nat)),
    B c m0 (i + 1) (γ'.tok c.worker) st' ∧ GhostOk D.rt D.T γ' st'.data.dmem ∧
    GhostStep c.worker γ γ' st.data.dmem st'.data.dmem ∧ (∀ q, fr q → γ'.gone q) ∧
    (¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ'.tok c.worker) ∧ (A → Kept st.data.dmem st'.data.dmem) ∧
    (∀ q, γ'.gone q → γ.gone q ∨ InWords (γ.tok c.worker) q) ∧
    (∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker → b ∈ bs ∨ b ∈ γ'.tok c.worker) ∧
    (∀ b ∈ bs, b ∈ γ'.rt.live ∧ b ∉ γ'.tok c.worker ∧ (b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker)) ∧
    (∀ p, InHole p → (st.data.dmem.get? p).isNone → (st'.data.dmem.get? p).isNone) ∧
    SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ (jWr D U W c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone) ∧
    if i + 1 = n c then Q c bs st'.data.dmem else bs = []

/-- **A job whose claims share nothing that one of them writes**, by the boundaries `B c m0 i tk` of claim `c`, entered
from `m0`, with the blocks `tk` in its worker's hands. -/
structure LocalJob [Host] (D : Disp) (U A : Prop) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) : Prop where
  pos : ∀ c, 0 < n c
  apart : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
    ¬ W c' q ∧ ¬ R c' q
  bytes : ∀ c q, ClaimOf D.T D.job.tasks c → R c q ∨ W c q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ¬ D.Barred q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fixed : ∀ c q, ClaimOf D.T D.job.tasks c → W c q → ¬ D.Fixed q
  frame : ∀ c bs d d', ClaimOf D.T D.job.tasks c → Q c bs d →
    (∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) → Q c bs d'
  start : ∀ c m0 tk, ClaimOf D.T D.job.tasks c →
    ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0 →
    rspOf m0 = D.stk c.worker →
    (D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) →
    (∀ q, R c q ∨ W c q → m0.dmem.get? q = D.mem.get? q) →
    KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem m0.dmem →
    (∃ line, ScratchAt m0.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line) →
    B c m0 0 tk ⟨m0, D.job.entry⟩
  stable : ∀ c m0 i tk st M', ClaimOf D.T D.job.tasks c → B c m0 i tk st →
    (∀ b ∈ tk, Mapped M' b.1 b.2) → KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M' →
    (∀ q, D.Local q ∨ R c q ∨ W c q ∨ Scr D.tbs D.off c.worker tk q → M'.get? q = st.data.dmem.get? q) →
    B c m0 i tk ⟨{ st.data with dmem := M' }, st.pc⟩
  walk : ∀ c m0 i γ st, ClaimOf D.T D.job.tasks c → i < n c → B c m0 i (γ.tok c.worker) st →
    GhostOk D.rt D.T γ st.data.dmem → rspOf m0 = D.stk c.worker →
    (∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
      (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q) →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    (¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ.tok c.worker) →
    Eventually (RunStepIn Host.exe D.rt (jRd D U R W c m0 γ) (jWr D U W c m0 γ))
      (fun st₁ ↦ D.stop st₁ ∨ SegPost D U A W Q n B c m0 i γ st (fun _ ↦ False) st₁ ∨
        FreeIn D.rt (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st₁ (SegPost D U A W Q n B c m0 i γ st) ∨
        ReallocIn D.rt (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st₁ (SegPost D U A W Q n B c m0 i γ st) ∨
        RtCallIn D.rt (D.tbs c.worker) (jRd D U R W c m0 γ) (jWr D U W c m0 γ) st₁
          (SegPost D U A W Q n B c m0 i γ st fun _ ↦ False)) st
  done : ∀ c m0 tk st, ClaimOf D.T D.job.tasks c → B c m0 (n c) tk st →
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line

namespace LocalJob

/-- The model: each claim counts its segments. -/
def tick (x : DataMem × Nat) : DataMem × Nat := (x.1, x.2 + 1)

/-- The shared memory and the ghost state after the segments that `s` counts: `K` are the blocks that the claims which
have returned kept. -/
structure Rep [Kraken.Labels] (D : Disp) (U A : Prop) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat) (M : DataMem) (γ : Ghost)
    (s : DataMem × (Claim → Nat)) : Prop where
  ghost : GhostOk D.rt D.T γ M
  local_ : ∀ q, D.Local q → (M.get? q).isSome
  gone : ∀ q, γ.gone q → Src D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem q
  same : SameOutside D.mem M (fun q ↦ D.Local q ∨ RtMem D.σ D.T D.lines D.mem q ∨
    (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∨
    ∃ c, ClaimOf D.T D.job.tasks c ∧ s.2 c ≠ 0 ∧ W c q)
  mono : A → Kept D.mem M
  unused : ¬ U → (∀ w < D.T, ∀ b ∈ lineTok (D.lines w), b ∈ γ.tok w) ∧ ∀ w < D.T, ∀ q,
    InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q → M.get? q = D.mem.get? q
  kept : ∃ (K : List (BitVec 64 × Nat)) (gs : Claim → List (BitVec 64 × Nat)),
    Since D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ γ K D.mem M ∧
    (∀ b ∈ K, b ∈ γ.rt.live ∧ (∀ w < D.T, b ∉ γ.tok w) ∧ (b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w))) ∧
    (∀ b ∈ K, ∃ c, ClaimOf D.T D.job.tasks c ∧ s.2 c = n c ∧ b ∈ gs c) ∧
    (∀ c c', c ≠ c' → ∀ b ∈ gs c, b ∉ gs c') ∧
    (∀ c, ∀ b ∈ gs c, b ∈ K) ∧
    ∀ c, ClaimOf D.T D.job.tasks c → s.2 c = n c → Q c (gs c) M ∧ ∀ b ∈ gs c, b ∈ K

/-- What `drain`'s precondition says of the entry (`DrainSpecMachine`), and that the pool's memory and what the pool's code
reads are off `drain`'s stack, the runtime's memory and the scratches. -/
structure EntryOk [Kraken.Labels] (D : Disp) : Prop where
  rt : RtAt D.rt D.σ D.mem
  tls : TlsScratch D.σ D.T D.tbs D.off D.lines D.mem
  loc : ∀ q, D.Local q → OffRt D.σ D.T D.tbs D.off D.lines q ∧ (D.mem.get? q).isSome
  cell : ∀ q, D.Id q → ¬ D.Stacks q
  bar : ∀ q, D.Barred q → ¬ D.Stacks q ∧ ¬ D.Id q ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fix : ∀ q, D.Fixed q → ¬ D.Stacks q ∧
    ¬ RtMem D.σ D.T D.lines D.mem q ∧ ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q

theorem wordAt_congr {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, h.2 ▸ ?_⟩
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.1 hi)]

theorem inRange_add {a : BitVec 64} {k n i : Nat} (hi : k + i < n) (hn : n ≤ 2 ^ 32) :
    InRange a n (a + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

theorem inRange_add0 {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 32) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  bv_omega

theorem scratchAt_congr {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat} (h : ScratchAt d cell line)
    (he : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q)
    (hm : Mapped d' line.1 (lineBytes * line.2)) : ScratchAt d' cell line := by
  obtain ⟨h1, h2, h3, ⟨l, h4, h5⟩, ⟨s, h6, h7⟩, h8, h9, -, h10, h11⟩ := h
  refine ⟨wordAt_congr h1 fun i hi ↦ he _ (inRange_add0 (by unfold scratchCellBytes; omega) (by decide)),
    wordAt_congr h2 fun i hi ↦ he _ (inRange_add (k := 8) (by unfold scratchCellBytes; omega) (by decide)),
    wordAt_congr h3 fun i hi ↦ he _ (inRange_add (k := 16) (by unfold scratchCellBytes; omega) (by decide)),
    ⟨l, wordAt_congr h4 fun i hi ↦ he _ (inRange_add (k := 24) (by unfold scratchCellBytes; omega) (by decide)), h5⟩,
    ⟨s, wordAt_congr h6 fun i hi ↦ he _ (inRange_add (k := 32) (by unfold scratchCellBytes; omega) (by decide)), h7⟩,
    h8, h9, hm, fun i hi ↦ by rw [he _ (inRange_add0 hi (by decide))]; exact h10 i hi, h11⟩

theorem mapped_at {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n) (hp : InRange a n p) :
    (d.get? p).isSome := by
  have := h (p - a).toNat hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

theorem mapped_line {d : DataMem} {γ : Ghost} {w : Nat} {line : BitVec 64 × Nat} (ht : γ.tok w = lineTok line)
    (h : ∀ b ∈ γ.tok w, Mapped d b.1 b.2) : Mapped d line.1 (lineBytes * line.2) := by
  by_cases hp : 0 < line.2
  · exact h (lineBlock line) (ht ▸ mem_lineTok.2 ⟨rfl, hp⟩)
  · intro i hi
    have : line.2 = 0 := by omega
    rw [this] at hi; omega

section
variable [Host] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat}
  {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}

/-- Where blocks come from. -/
abbrev S0 (D : Disp) (q : BitVec 64) : Prop :=
  Src D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem q

theorem EntryOk.loc_src (E : EntryOk D) {q : BitVec 64} (h : D.Local q) : ¬ S0 D q := by
  obtain ⟨⟨h1, -, h3⟩, h2⟩ := E.loc q h
  rw [S0, src_iff]
  rintro (h4 | h4 | ⟨w, hw, h4⟩)
  · exact h1 h4
  · rw [← Option.not_isSome, h2] at h4; cases h4
  · exact h3 w hw (.inr h4)

theorem EntryOk.cell_src (E : EntryOk D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : ¬ S0 D q := cell_off E.tls hw h

theorem EntryOk.cell_loc (E : EntryOk D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : ¬ D.Local q :=
  fun hl ↦ (E.loc q hl).1.2.2 w hw (.inl h)

theorem EntryOk.cell_apart (E : EntryOk D) {w v : Nat} (hw : w < D.T) (hv : v < D.T) (hne : w ≠ v) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) :
    ¬ InRange (scratchCell (D.tbs v) D.off) scratchCellBytes q :=
  fun h' ↦ (E.tls w hw).2.2.1 v hv hne q (.inl h) (.inl h')

theorem EntryOk.cell_mapped (E : EntryOk D) {w : Nat} (hw : w < D.T) {q : BitVec 64}
    (h : InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) : (D.mem.get? q).isSome :=
  mapped_at (E.tls w hw).1.2.2.2.2.2.2.2.2.1 h

variable {M : DataMem} {γ : Ghost} {s : DataMem × (Claim → Nat)}

theorem Rep.own (h : Rep D U A R W Q n M γ s) {q : BitVec 64} (ho : γ.rt.own q) : S0 D q := by
  obtain ⟨K, gs, hs, -⟩ := h.kept
  exact hs.own q ho

theorem Rep.tok (h : Rep D U A R W Q n M γ s) {w : Nat} (hw : w < D.T) {q : BitVec 64} (ho : InWords (γ.tok w) q) :
    S0 D q := by
  obtain ⟨K, gs, hs, -⟩ := h.kept
  obtain ⟨b, hb, hq⟩ := ho
  rcases hs.held w hw b hb with ⟨v, hv, h1⟩ | h1
  · exact .inr (.inr ⟨v, hv, b, h1, hq⟩)
  · exact hs.born b (h.ghost.2.1 w hw b hb) h1 q hq

theorem Rep.mapped (h : Rep D U A R W Q n M γ s) {q : BitVec 64} (hq : ¬ S0 D q) (hm : (D.mem.get? q).isSome) :
    (M.get? q).isSome := by
  obtain ⟨K, gs, hs, -⟩ := h.kept
  exact hs.kept q hq hm

/-- What was mapped at the entry stays mapped, but for the memory blocks come from. -/
theorem Rep.keptOff (h : Rep D U A R W Q n M γ s) : KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M :=
  fun _ hn hm ↦ h.mapped (fun h ↦ hn (src_iff.1 h)) hm

/-- A byte of no block and mapped at the entry is not the runtime's, not freed, in no worker's block, and mapped. -/
theorem Rep.plain (h : Rep D U A R W Q n M γ s) {q : BitVec 64} (hq : ¬ S0 D q) (hm : (D.mem.get? q).isSome) :
    (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ∀ w < D.T, ¬ InWords (γ.tok w) q :=
  ⟨h.mapped hq hm, fun h1 ↦ hq (h.own h1), fun h1 ↦ hq (h.gone q h1), fun _ hw h1 ↦ hq (h.tok hw h1)⟩

theorem Rep.held (h : Rep D U A R W Q n M γ s) {w : Nat} (hw : w < D.T) {q : BitVec 64} (hq : InWords (γ.tok w) q) :
    (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q := by
  obtain ⟨b, hb, hq⟩ := hq
  have hl := h.ghost.2.1 w hw b hb
  refine ⟨mapped_at (h.ghost.1.2.1.2.2 b hl).1 hq, fun ho ↦ ?_, fun hg ↦ h.ghost.2.2.2 q hg ⟨b, hl, hq⟩⟩
  have := h.ghost.1.2.1.1 b hl (q - b.1).toNat hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  exact this ho

theorem tok_apart {rt : Runtime} {T : Nat} (h : GhostOk rt T γ M) {w v : Nat} (hw : w < T) (hv : v < T) (hne : w ≠ v)
    {q : BitVec 64} (hq : InWords (γ.tok w) q) : ¬ InWords (γ.tok v) q := by
  rintro ⟨b', hb', hq'⟩
  obtain ⟨b, hb, hq⟩ := hq
  exact h.2.2.1 w hw v hv hne b hb (live_eq h (h.2.1 w hw b hb) (h.2.1 v hv b' hb') hq hq' ▸ hb')

/-- The ghost state holds in memory that agrees on the runtime's bytes and the GOT slots, and keeps blocks mapped. -/
theorem ghostOk_congr {rt : Runtime} {T : Nat} {d d' : DataMem} (h : GhostOk rt T γ d)
    (ho : ∀ q, γ.rt.own q → d'.get? q = d.get? q) (hk : ∀ q, (d.get? q).isSome → (d'.get? q).isSome)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, d'.get? (gotAddr l + BitVec.ofNat 64 i) = d.get? (gotAddr l + BitVec.ofNat 64 i)) :
    GhostOk rt T γ d' := by
  obtain ⟨⟨hi, ⟨hl1, hl2, hl3⟩, hg1, hg2⟩, hr⟩ := h
  exact ⟨⟨rt.inv_frame _ _ _ hi ho, ⟨hl1, hl2, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hl3 b hb).1 i hi), (hl3 b hb).2⟩⟩,
    fun l hl ↦ ⟨wordAt_congr (hg1 l hl).1 (hg l hl), (hg1 l hl).2⟩, hg2⟩, hr⟩

theorem Rep.view (E : EntryOk D) (J : LocalJob D U A R W Q n B) (h : Rep D U A R W Q n M γ s) {M' : DataMem}
    (hv : D.View M M') : Rep D U A R W Q n M' γ s ∧
      ∀ w < D.T, AtRest D.tbs D.off γ M w → AtRest D.tbs D.off γ M' w := by
  have hsome := view_isSome hv h.local_
  have hg : GhostOk D.rt D.T γ M' := by
    refine ghostOk_congr h.ghost (fun q hq ↦ (hv q).1 fun hl ↦ E.loc_src hl (h.own hq)) (fun q hq ↦ by rw [hsome]; exact hq)
      fun l hl i hi ↦ (hv _).1 fun hl' ↦ (E.loc _ hl').1.2.1 l hl i hi (by simp [InRange])
  refine ⟨⟨hg, fun q hq ↦ (hv q).2 hq, h.gone, fun q hq ↦ ?_, fun ha p hp ↦ (hsome p).trans (h.mono ha p hp), fun hu ↦ ⟨(h.unused hu).1, fun w hw q hq ↦
    ((hv q).1 (E.cell_loc hw hq)).trans ((h.unused hu).2 w hw q hq)⟩, ?_⟩, fun w hw ⟨line, h1, h2⟩ ↦ ⟨line, ?_, h2⟩⟩
  · rw [(hv q).1 fun hl ↦ hq (.inl hl)]; exact h.same q hq
  · obtain ⟨K, gs, h1, h2, h3, h3', h3'', h4⟩ := h.kept
    refine ⟨K, gs, h1.view hsome, h2, h3, h3', h3'', fun c hc hn ↦ ⟨J.frame c _ _ _ hc (h4 c hc hn).1 fun q hq ↦ (hv q).1 fun hl ↦ ?_,
      (h4 c hc hn).2⟩⟩
    rcases hq with hq | hq | ⟨b, hb, hq⟩
    · exact (J.bytes c q hc (.inl hq)).1 hl
    · exact (J.bytes c q hc (.inr hq)).1 hl
    · obtain ⟨h5, -, h6⟩ := h2 b ((h4 c hc hn).2 b hb)
      refine E.loc_src hl ?_
      rcases h6 with h6 | ⟨w, hw, h6⟩
      · exact h1.born b h5 h6 q hq
      · exact .inr (.inr ⟨w, hw, b, h6, hq⟩)
  · exact scratchAt_congr h1 (fun q hq ↦ (hv q).1 (E.cell_loc hw hq))
      (mapped_line h2 fun b hb ↦ (hg.1.2.1.2.2 b (hg.2.1 w hw b hb)).1)

/-- Claim `c` at its boundary `i`. -/
def At (D : Disp) (U A : Prop) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (n : Claim → Nat)
    (B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop)
    (c : Claim) (m0 : MachineData) (i : Nat) (γ : Ghost) (on : Option OnceRun) (st : MachineState)
    (s : DataMem × (Claim → Nat)) : Prop :=
  on = none ∧ ClaimOf D.T D.job.tasks c ∧ i ≤ n c ∧ s.2 c = i ∧
    rspOf m0 = D.stk c.worker ∧
    (∀ c', s.2 c' ≠ 0 → c' = c ∨ RangesApart c c') ∧ B c m0 i (γ.tok c.worker) st ∧ Rep D U A R W Q n st.data.dmem γ s

omit [Host] in
theorem ne_of_apart {c c' : Claim} (hc : c.start < c.stop) (hc' : c'.start < c'.stop) (h : RangesApart c c') : c ≠ c' := by
  rintro rfl
  unfold RangesApart at h
  omega

omit [Host] in
theorem run_tick (c : Claim) (s : DataMem × (Claim → Nat)) (c' : Claim) :
    (runSteps ([tick].map (liftStep c)) s).2 c' = if c' = c then s.2 c + 1 else s.2 c' := rfl

omit [Host] in
theorem getD_rep {n i : Nat} (h : i < n) :
    (List.replicate n [tick]).getD i [] = [tick] := by
  simp [List.getD_eq_getElem?_getD, h]

omit [Host] in
theorem scratch_stk {m0 : MachineData} {w : Nat} (h : rspOf m0 = D.stk w) {q : BitVec 64} (hq : scratchRet m0 D.S q) :
    D.Stk w q := by unfold scratchRet at hq; rwa [h] at hq

omit [Host] in
theorem scratch_local {m0 : MachineData} {c : Claim} (h : rspOf m0 = D.stk c.worker) (hc : ClaimOf D.T D.job.tasks c)
    {q : BitVec 64} (hq : scratchRet m0 D.S q) : D.Local q := .inl (.inl ⟨_, hc.2.2, scratch_stk h hq⟩)

omit [Host] in
/-- The footprint is the claim's bytes, its stack, its scratch's cell and its blocks. -/
theorem jWr_cases {c : Claim} {m0 : MachineData} {q : BitVec 64} (h : jWr D U W c m0 γ q) :
    W c q ∨ scratchRet m0 D.S q ∨ (U ∧ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q) ∨
      InWords (γ.tok c.worker) q :=
  h.imp id (Or.imp id (Or.imp id fun ⟨b, hb, _, hq⟩ ↦ ⟨b, hb, hq⟩))

/-- Outside its footprint, the runtime's memory and the unmapped, nothing that another party needs is touched. -/
theorem jWr_off (h : Rep D U A R W Q n M γ s) {c : Claim} {m0 : MachineData}
    (hc : ClaimOf D.T D.job.tasks c) (hm : rspOf m0 = D.stk c.worker) {q : BitVec 64}
    (hl : ¬ D.Local q) (hs : ¬ S0 D q) (hW : ¬ W c q) (hC : ¬ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q) :
    ¬ jWr D U W c m0 γ q := by
  intro h1
  rcases jWr_cases h1 with h1 | h1 | ⟨-, h1⟩ | h1
  · exact hW h1
  · exact hl (scratch_local hm hc h1)
  · exact hC h1
  · exact hs (h.tok hc.2.2 h1)

/-- **One segment keeps `Rep`.** -/
theorem Rep.step (E : EntryOk D) (J : LocalJob D U A R W Q n B) {c : Claim} {m0 : MachineData} {i : Nat}
    {d' : DataMem} {γ' : Ghost} {bs : List (BitVec 64 × Nat)} (h : Rep D U A R W Q n M γ s)
    (hc : ClaimOf D.T D.job.tasks c) (hi : i < n c) (hsi : s.2 c = i)
    (hm : rspOf m0 = D.stk c.worker)
    (hap : ∀ c', s.2 c' ≠ 0 → c' = c ∨ RangesApart c c')
    (hg : GhostOk D.rt D.T γ' d') (hgs : GhostStep c.worker γ γ' M d')
    (huse : ¬ U → ∀ b ∈ lineTok (D.lines c.worker), b ∈ γ'.tok c.worker) (hmono : A → Kept M d')
    (hgone : ∀ q, γ'.gone q → γ.gone q ∨ InWords (γ.tok c.worker) q)
    (hnew : ∀ b ∈ γ'.rt.live, b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker → b ∈ bs ∨ b ∈ γ'.tok c.worker)
    (hbs : ∀ b ∈ bs, b ∈ γ'.rt.live ∧ b ∉ γ'.tok c.worker ∧ (b ∉ γ.rt.live ∨ b ∈ γ.tok c.worker))
    (hhole : ∀ p, InHole p → (M.get? p).isNone → (d'.get? p).isNone)
    (hsame : SameOutside M d' (fun q ↦ (jWr D U W c m0 γ q ∧ ¬ D.Id q) ∨ γ.rt.own q ∨ (M.get? q).isNone))
    (hQ : if i + 1 = n c then Q c bs d' else bs = []) :
    Rep D U A R W Q n d' γ' (runSteps ([tick].map (liftStep c)) s) := by
  have hw := hc.2.2
  have same : ∀ q, ¬ D.Local q → ¬ S0 D q → (D.mem.get? q).isSome → ¬ W c q →
      ¬ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → d'.get? q = M.get? q := by
    intro q h1 h2 h3 h4 h5
    have hp := h.plain h2 h3
    refine hsame q ?_
    rintro (h6 | h6 | h6)
    · exact jWr_off h hc hm h1 h2 h4 h5 h6.1
    · exact hp.2.1 h6
    · rw [← Option.not_isSome, hp.1] at h6; cases h6
  have hs2 : ∀ c', s.2 c' ≠ 0 → (runSteps ([tick].map (liftStep c)) s).2 c' ≠ 0 := by
    intro c' h1
    rw [run_tick]; split <;> omega
  constructor
  case ghost => exact hg
  case local_ =>
    intro q hq
    have hp := h.plain (E.loc_src hq) (E.loc q hq).2
    exact hgs.1 q (fun h1 ↦ h1.elim hp.2.1 (hp.2.2.2 _ hw)) (h.local_ q hq)
  case gone => exact fun q hq ↦ (hgone q hq).elim (h.gone q) (h.tok hw)
  case same =>
    intro q hq
    simp only [not_or, not_exists, not_and] at hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    have h2' : ¬ S0 D q := fun h5 ↦ h2 (src_iff.1 h5)
    have h5 : (D.mem.get? q).isSome := by
      cases e : (D.mem.get? q).isSome with
      | true => rfl
      | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) h2
    rw [same q h1 h2' h5 (h4 c hc (by rw [run_tick, ite_eq_left rfl]; omega)) (h3 _ hw)]
    refine h.same q ?_
    rintro (h6 | h6 | ⟨w, h6, h7⟩ | ⟨c', h6, h7, h8⟩)
    · exact h1 h6
    · exact h2 h6
    · exact h3 w h6 h7
    · exact h4 c' h6 (hs2 c' h7) h8
  case mono => exact fun ha p hp ↦ hmono ha p (h.mono ha p hp)
  case unused =>
    intro hu
    obtain ⟨u1, u2⟩ := h.unused hu
    refine ⟨fun w hwT ↦ ?_, fun w hwT q hq ↦ (hsame q ?_).trans (u2 w hwT q hq)⟩
    · by_cases e : w = c.worker
      · rw [e]; exact huse hu
      · rw [hgs.2.1 w e]; exact u1 w hwT
    · have hp := h.plain (E.cell_src hwT hq) (E.cell_mapped hwT hq)
      rintro (⟨h6 | h6 | h6, -⟩ | h6 | h6)
      · exact (J.bytes c q hc (.inr h6)).2.2.2.2 w hwT hq
      · exact E.cell_loc hwT hq (scratch_local hm hc h6)
      · exact h6.elim (fun h7 ↦ hu h7.1) fun ⟨b, hb, _, h7⟩ ↦ E.cell_src hwT hq (h.tok hw ⟨b, hb, h7⟩)
      · exact hp.2.1 h6
      · rw [← Option.not_isSome, hp.1] at h6; cases h6
  case kept =>
    obtain ⟨K, gs, h1, h2, h3, h3', h3'', h4⟩ := h.kept
    have hlen : s.2 c ≠ n c := by omega
    have hfresh : ∀ b ∈ bs, b ∉ K := fun b hb hk ↦
      (hbs b hb).2.2.elim (fun h5 ↦ h5 (h2 b hk).1) ((h2 b hk).2.1 _ hw)
    refine ⟨K ++ bs, fun c' ↦ if c' = c then bs else gs c', ?_, ?_, ?_, fun a a' hne b hb hb' ↦ ?_, fun a b hb ↦ ?_, ?_⟩
    · exact h1.step hw h.ghost.2.1 hgs (fun b hb ↦ List.mem_append_left _ hb)
        (fun b hb hb' ↦ (hnew b hb hb').imp (List.mem_append_right _) id) hhole
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨h5, h6, h7⟩ := h2 b hb
        refine ⟨(hgs.2.2.1 b h5).resolve_right (h6 _ hw), fun v hv h8 ↦ ?_, h7⟩
        by_cases e : v = c.worker
        · rw [e] at h8
          exact (hgs.2.2.2.2.2.1 b h8).elim (h6 _ hw) fun h9 ↦ h9 h5
        · rw [hgs.2.1 v e] at h8; exact h6 v hv h8
      · obtain ⟨h5, h6, h7⟩ := hbs b hb
        refine ⟨h5, fun v hv h8 ↦ ?_, ?_⟩
        · by_cases e : v = c.worker
          · exact h6 (e ▸ h8)
          · rw [hgs.2.1 v e] at h8
            exact h7.elim (fun h9 ↦ h9 (h.ghost.2.1 v hv b h8)) fun h9 ↦ h.ghost.2.2.1 _ hw v hv (Ne.symm e) b h9 h8
        · by_cases h8 : b ∈ D.σ.live
          · rcases h7 with h7 | h7
            · exact .inr ((h1.live b h8).resolve_left h7)
            · exact .inr ((h1.held _ hw b h7).resolve_right fun h9 ↦ h9 h8)
          · exact .inl h8
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨c', h5, h6, h7⟩ := h3 b hb
        have hne : c' ≠ c := fun e ↦ hlen (e ▸ h6)
        exact ⟨c', h5, by rw [run_tick, ite_eq_right hne]; exact h6, by simp only [ite_eq_right hne]; exact h7⟩
      · by_cases e : i + 1 = n c
        · exact ⟨c, hc, by rw [run_tick, ite_eq_left rfl, hsi]; exact e, by simp only [ite_true]; exact hb⟩
        · rw [ite_eq_right e] at hQ; rw [hQ] at hb; cases hb
    · by_cases e : a = c <;> by_cases e' : a' = c
      · exact hne (e.trans e'.symm)
      · simp only [ite_eq_left e, ite_eq_right e'] at hb hb'
        exact hfresh b hb (h3'' a' b hb')
      · simp only [ite_eq_right e, ite_eq_left e'] at hb hb'
        exact hfresh b hb' (h3'' a b hb)
      · simp only [ite_eq_right e, ite_eq_right e'] at hb hb'
        exact h3' a a' hne b hb hb'
    · by_cases e : a = c
      · simp only [ite_eq_left e] at hb
        exact List.mem_append_right _ hb
      · simp only [ite_eq_right e] at hb
        exact List.mem_append_left _ (h3'' a b hb)
    · intro c' hc' hn'
      rw [run_tick] at hn'
      by_cases e : c' = c
      · subst e
        rw [ite_eq_left rfl, hsi] at hn'
        rw [ite_eq_left hn'] at hQ
        simp only [ite_true]
        exact ⟨hQ, fun b hb ↦ List.mem_append_right _ hb⟩
      · rw [ite_eq_right e] at hn'
        simp only [ite_eq_right e]
        obtain ⟨h5, h6⟩ := h4 c' hc' hn'
        have hra := (hap c' (by have := J.pos c'; omega)).resolve_left e
        refine ⟨J.frame c' _ _ _ hc' h5 fun q hq ↦ ?_, fun b hb ↦ List.mem_append_left _ (h6 b hb)⟩
        have job : R c' q ∨ W c' q → d'.get? q = M.get? q := fun hq ↦ by
          obtain ⟨a1, a2, a3, -, a4⟩ := J.bytes c' q hc' hq
          exact same q a1 (fun h7 ↦ a3 (src_iff.1 h7)) a2 (fun h7 ↦ (J.apart c c' hc hc' hra q h7).elim fun x y ↦
            hq.elim y x) (a4 _ hw)
        rcases hq with hq | hq | ⟨b, hb, hq⟩
        · exact job (.inl hq)
        · exact job (.inr hq)
        · obtain ⟨h7, h8, h9⟩ := h2 b (h6 b hb)
          have hsrc : S0 D q := by
            rcases h9 with h9 | ⟨w, hw', h9⟩
            · exact h1.born b h7 h9 q hq
            · exact .inr (.inr ⟨w, hw', b, h9, hq⟩)
          refine hsame q ?_
          rintro (⟨h10 | h10 | ⟨-, h10⟩ | ⟨b', h10, -, h11⟩, -⟩ | h10 | h10)
          · exact (J.bytes c q hc (.inr h10)).2.2.1 (src_iff.1 hsrc)
          · exact E.loc_src (scratch_local hm hc h10) hsrc
          · exact E.cell_src hw h10 hsrc
          · exact h8 _ hw (live_eq h.ghost h7 (h.ghost.2.1 _ hw b' h10) hq h11 ▸ h10)
          · have := h.ghost.1.2.1.1 b h7 (q - b.1).toNat hq
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
            exact this h10
          · rw [← Option.not_isSome, mapped_at (h.ghost.1.2.1.2.2 b h7).1 hq] at h10; cases h10

theorem segEnd_of {rt : Runtime} {tb : BitVec 64} {rd wr oR oW held Sh : BitVec 64 → Prop} {st : MachineState}
    {G : (BitVec 64 → Prop) → MachineState → Prop} {G' : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (hG : ∀ fr st', G fr st' → G' fr none st')
    (h : G (fun _ ↦ False) st ∨ FreeIn rt rd wr st G ∨ ReallocIn rt rd wr st G ∨ RtCallIn rt tb rd wr st (G fun _ ↦ False)) :
    SegEnd Host.exe rt tb none rd wr oR oW held Sh st G' := by
  rcases h with h | ⟨S, σ, k, hb, h1, h2, h3, h4, h5⟩ | ⟨S, σ, k, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | h
  · exact .inl (hG _ _ h)
  · exact .inr (.inr (.inl ⟨S, σ, k, hb, h1, h2, h3, h4, fun st' h ↦ hG _ _ (h5 st' h)⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, σ, k, hb, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun st' h ↦ hG _ _ (h10 st' h)⟩)))
  · exact .inr (.inr (.inr (.inr (.inl (h.mono fun _ h ↦ hG _ _ h)))))

/-- **Such a job realizes its count of segments.** -/
theorem codeSteps (E : EntryOk D) (J : LocalJob D U A R W Q n B) :
    CodeSteps D A (fun c ↦ List.replicate (n c) tick) (fun _ ↦ 0) (fun _ ↦ True) (fun _ _ ↦ True) (LocalPost D U A W Q)
      (Rep D U A R W Q n)
      (fun c _ γ q ↦ ClaimOf D.T D.job.tasks c ∧ (R c q ∨ W c q ∨ Scr D.tbs D.off c.worker (γ.tok c.worker) q))
      (fun c m0 _ γ _ ↦ jRd D U R W c m0 γ) (fun c m0 _ γ _ ↦ jWr D U W c m0 γ)
      (fun c ↦ List.replicate (n c) [tick]) (At D U A R W Q n B) (fun _ _ _ ↦ False)
      (fun c _ _ s ↦ ClaimOf D.T D.job.tasks c ∧ s.2 c = n c) := by
  constructor
  case init =>
    have hg : GhostOk D.rt D.T ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.mem := by
      refine ⟨E.rt, fun w hw b hb ↦ ?_, fun w hw w' hw' hne b hb hb' ↦ ?_, fun _ h ↦ h.elim⟩
      · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
        exact (E.tls w hw).2.1 h
      · obtain ⟨rfl, h⟩ := mem_lineTok.1 hb
        obtain ⟨e, -⟩ := mem_lineTok.1 hb'
        have h0 : InRange (lineBlock (D.lines w)).1 (lineBlock (D.lines w)).2 (lineBlock (D.lines w)).1 := by
          simp [InRange, lineBlock, lineBytes]; omega
        exact (E.tls w hw).2.2.1 w' hw' hne _ (.inr h0) (.inr (e ▸ h0))
    refine ⟨hg, fun q hq ↦ (E.loc q hq).2, fun _ h ↦ h.elim, fun _ _ ↦ rfl, fun _ _ h ↦ h, fun _ ↦ ⟨fun _ _ _ h ↦ h, fun _ _ _ _ ↦ rfl⟩, [], fun _ ↦ [],
      Since.refl _ _ _, ?_, ?_, fun _ _ _ _ hb ↦ (nomatch hb), fun _ _ hb ↦ (nomatch hb), ?_⟩
    · intro b hb; cases hb
    · intro b hb; cases hb
    · intro c _ hn
      have := J.pos c
      exact absurd hn.symm (by show n c ≠ 0; omega)
  case ghost => exact fun M γ s h ↦ ⟨h.ghost, h.local_⟩
  case pool => exact fun M M' γ s h hv ↦ h.view E J hv
  case flat => intro c; simp
  case start =>
    intro c m0 γ s hc _ hcp hstk hid hrep ⟨line, h1, h2⟩ hs _ _ hap
    refine ⟨rfl, hc, Nat.zero_le _, hs, hstk, fun c' h ↦ .inr (hap c' h), J.start c m0 _ hc hcp hstk hid (fun q hq ↦ ?_)
      hrep.keptOff ⟨line, h1, h2⟩, hrep⟩
    obtain ⟨a1, -, a3, -, a4⟩ := J.bytes c q hc hq
    refine hrep.same q ?_
    rintro (h3 | h3 | ⟨w, hw, h3⟩ | ⟨c', h3, h4, h5⟩)
    · exact a1 h3
    · exact a3 h3
    · exact a4 w hw h3
    · obtain ⟨h6, h7⟩ := J.apart c' c h3 hc (rangesApart_symm (hap c' h4)) q h5
      exact hq.elim h7 h6
  case rep => exact fun c m0 i γ on st s h ↦ h.2.2.2.2.2.2.2
  case foot =>
    rintro c m0 i γ on st s q ⟨-, hc, -, -, hstk, -, -, hr⟩ hq
    have loc : ∀ q, D.Local q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q := fun q hq ↦
      let hp := hr.plain (E.loc_src hq) (E.loc q hq).2
      ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have wr : jWr D U W c m0 γ q → ¬ D.Fixed q := by
      intro h1 hf
      rcases jWr_cases h1 with h1 | h1 | ⟨-, h1⟩ | h1
      · exact J.fixed c q hc h1 hf
      · exact (E.fix q hf).1 (.inl ⟨_, hc.2.2, scratch_stk hstk h1⟩)
      · exact (E.fix q hf).2.2 _ hc.2.2 h1
      · exact (E.fix q hf).2.1 (src_iff.1 (hr.tok hc.2.2 h1))
    have job : R c q ∨ W c q → (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ ¬ D.Barred q ∧
        (D.Local q → D.Stk c.worker q ∨ InRange (D.idAt c.worker) 8 q) ∧ (jWr D U W c m0 γ q → ¬ D.Fixed q) := fun hq ↦ by
      obtain ⟨a1, a2, a3, a4, -⟩ := J.bytes c q hc hq
      have hp := hr.plain (fun h ↦ a3 (src_iff.1 h)) a2
      exact ⟨hp.1, hp.2.1, hp.2.2.1, a4, fun h ↦ absurd h a1, wr⟩
    rcases hq with (h1 | h1 | h1) | h1
    · exact job (.inl h1)
    · have hi : D.Id q := .inr ⟨h1.1, _, hc.2.2, h1.2⟩
      obtain ⟨b1, b2, b3⟩ := loc q (.inr (.inl hi))
      exact ⟨b1, b2, b3, fun h ↦ (E.bar q h).2.1 hi, fun _ ↦ .inr h1.2, wr⟩
    all_goals
      rcases jWr_cases h1 with h1 | h1 | ⟨-, h1⟩ | h1
      · exact job (.inr h1)
      · have h2 := scratch_stk hstk h1
        have h3 : D.Stacks q := .inl ⟨_, hc.2.2, h2⟩
        obtain ⟨b1, b2, b3⟩ := loc q (.inl h3)
        exact ⟨b1, b2, b3, fun h ↦ (E.bar q h).1 h3, fun _ ↦ .inl h2, wr⟩
      · have hp := hr.plain (E.cell_src hc.2.2 h1) (E.cell_mapped hc.2.2 h1)
        exact ⟨hp.1, hp.2.1, hp.2.2.1, fun h ↦ (E.bar q h).2.2.2 _ hc.2.2 h1,
          fun h ↦ absurd h (E.cell_loc hc.2.2 h1), wr⟩
      · obtain ⟨b1, b2, b3⟩ := hr.held hc.2.2 h1
        have hs := hr.tok hc.2.2 h1
        exact ⟨b1, b2, b3, fun h ↦ (E.bar q h).2.2.1 (src_iff.1 hs), fun h ↦ absurd hs (E.loc_src h), wr⟩
  case seg =>
    rintro c m0 i γ on st s held hi ⟨rfl, hc, -, hsi, hstk, hap, hb, hr⟩ - -
    have hi' : i < n c := by simpa using hi
    have hw := hc.2.2
    rw [getD_rep hi']
    refine Eventually.monoR (J.walk c m0 i γ st hc hi' hb hr.ghost hstk (fun q hm hn ↦
      let hp := hr.plain (fun h ↦ hn (src_iff.1 h)) hm
      ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun q hq ↦ src_iff.1 (hr.tok hw hq)) fun hu ↦ (hr.unused hu).1 _ hw) fun st₁ hs₁ ↦ hs₁.imp id fun hs₁ ↦ ?_
    refine segEnd_of (fun fr st' hG ↦ ?_) hs₁
    obtain ⟨γ', bs, k1, k2, k3, k4, k4', ka, k5, k6, k7, k8, k9, k10⟩ := hG
    have hrep := hr.step E J hc hi' hsi hstk hap k2 k3 k4' ka k5 k6 k7 k8 k9 k10
    have cellSame : ∀ w < D.T, w ≠ c.worker → ∀ q, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q →
        st'.data.dmem.get? q = st.data.dmem.get? q := by
      intro w hwT hne q hq
      have hp := hr.plain (E.cell_src hwT hq) (E.cell_mapped hwT hq)
      refine k9 q ?_
      rintro (h6 | h6 | h6)
      · exact jWr_off hr hc hstk (E.cell_loc hwT hq) (E.cell_src hwT hq)
          (fun h ↦ (J.bytes c q hc (.inr h)).2.2.2.2 w hwT hq) (E.cell_apart hwT hw hne hq) h6.1
      · exact hp.2.1 h6
      · rw [← Option.not_isSome, hp.1] at h6; cases h6
    refine ⟨γ', ⟨rfl, hc, hi', by rw [run_tick, ite_eq_left rfl, hsi], hstk, fun c' h ↦ ?_, k1, hrep⟩, k3, k4, ka,
      fun w hwT hne ⟨line, h1, h2⟩ ↦ ⟨line, ?_, by rw [k3.2.1 w hne]; exact h2⟩, fun c' hra q hl hq ↦ ?_⟩
    · by_cases e : c' = c
      · exact .inl e
      · rw [run_tick, ite_eq_right e] at h; exact hap c' h
    · exact scratchAt_congr h1 (cellSame w hwT hne) (mapped_line (γ := γ') (by rw [k3.2.1 w hne]; exact h2)
        fun b hb ↦ (k2.1.2.1.2.2 b (k2.2.1 w hwT b hb)).1)
    · obtain ⟨⟨m0', hc', hq⟩, hne⟩ := hq.resolve_right id
      have job : R c' q ∨ W c' q → st'.data.dmem.get? q = st.data.dmem.get? q := fun hq ↦ by
        obtain ⟨a1, a2, a3, -, a4⟩ := J.bytes c' q hc' hq
        have hp := hr.plain (fun h ↦ a3 (src_iff.1 h)) a2
        refine k9 q ?_
        rintro (h6 | h6 | h6)
        · exact jWr_off hr hc hstk a1 (fun h ↦ a3 (src_iff.1 h))
            (fun h7 ↦ (J.apart c c' hc hc' hra q h7).elim fun x y ↦ hq.elim y x) (a4 _ hw) h6.1
        · exact hp.2.1 h6
        · rw [← Option.not_isSome, hp.1] at h6; cases h6
      rcases hq with hq | hq | hq | hq
      · exact job (.inl hq)
      · exact job (.inr hq)
      · exact cellSame _ hc'.2.2 (Ne.symm hne) q hq
      · have hsrc := hr.tok hc'.2.2 hq
        have hh := hr.held hc'.2.2 hq
        refine k9 q ?_
        rintro (⟨h6 | h6 | ⟨-, h6⟩ | ⟨b, hb, -, h6⟩, -⟩ | h6 | h6)
        · exact (J.bytes c q hc (.inr h6)).2.2.1 (src_iff.1 hsrc)
        · exact hl (scratch_local hstk hc h6)
        · exact E.cell_src hw h6 hsrc
        · exact tok_apart hr.ghost hw hc'.2.2 hne ⟨b, hb, h6⟩ hq
        · exact hh.2.1 h6
        · rw [← Option.not_isSome, hh.1] at h6; cases h6
  case excl =>
    rintro c c' m0 m0' i i' γ on on' st st' s q ⟨hne, hra⟩ ⟨-, hc, -, -, hstk, -, -, hr⟩ ⟨-, hc', -, -, hstk', -, -, -⟩ hq hl
    have key : ¬ jRd D U R W c' m0' γ q := by
      have loc : ¬ ((D.idsOk ∧ InRange (D.idAt c'.worker) 8 q) ∨ scratchRet m0' D.S q) := by
        rintro (h | h)
        · exact hl (.inr (.inl (.inr ⟨h.1, _, hc'.2.2, h.2⟩)))
        · exact hl (scratch_local hstk' hc' h)
      rintro h
      have h : R c' q ∨ W c' q ∨ Scr D.tbs D.off c'.worker (γ.tok c'.worker) q := by
        rcases h with h | h | h
        · exact .inl h
        · exact absurd (.inl h) loc
        · rcases jWr_cases h with h | h | ⟨-, h⟩ | h
          · exact .inr (.inl h)
          · exact absurd (.inr h) loc
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
      rcases jWr_cases hq with hq | hq | ⟨-, hq⟩ | hq
      · obtain ⟨-, -, a3, -, a4⟩ := J.bytes c q hc (.inr hq)
        obtain ⟨b1, b2⟩ := J.apart c c' hc hc' hra q hq
        rcases h with h | h | h | h
        · exact b2 h
        · exact b1 h
        · exact a4 _ hc'.2.2 h
        · exact a3 (src_iff.1 (hr.tok hc'.2.2 h))
      · exact hl (scratch_local hstk hc hq)
      · rcases h with h | h | h | h
        · exact (J.bytes c' q hc' (.inl h)).2.2.2.2 _ hc.2.2 hq
        · exact (J.bytes c' q hc' (.inr h)).2.2.2.2 _ hc.2.2 hq
        · exact E.cell_apart hc.2.2 hc'.2.2 hne hq h
        · exact E.cell_src hc.2.2 hq (hr.tok hc'.2.2 h)
      · have hsrc := hr.tok hc.2.2 hq
        rcases h with h | h | h | h
        · exact (J.bytes c' q hc' (.inl h)).2.2.1 (src_iff.1 hsrc)
        · exact (J.bytes c' q hc' (.inr h)).2.2.1 (src_iff.1 hsrc)
        · exact E.cell_src hc'.2.2 h hsrc
        · exact tok_apart hr.ghost hc.2.2 hc'.2.2 hne hq h
    exact ⟨key, fun h ↦ key (.inr (.inr h))⟩
  case held => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ ↦ nomatch h.1
  case keep =>
    intro c c' m0 i γ γ' on st s s' q _ _ _ ht
    unfold jRd jWr
    rw [ht]
    exact ⟨id, id⟩
  case stable =>
    rintro c c' m0 i γ γ' on st s s' M' ⟨hon, hc, hi, hsi, hstk, hap, hb, hr⟩ ⟨hc', hra, j, rfl⟩ hne hrep hgs _ hsame
    have ht : γ'.tok c.worker = γ.tok c.worker := hgs.2.1 _ hne
    have hcc := ne_of_apart hc.1 hc'.1 hra
    have hrun : ∀ x, x ≠ c' → (runSteps (((List.replicate (n c') [tick]).getD j []).map (liftStep c')) s).2 x = s.2 x := by
      intro x hx
      exact runLift_other hx _ s
    refine ⟨hon, hc, hi, (hrun c hcc).trans hsi, hstk, fun x hx ↦ ?_, ?_, hrep⟩
    · by_cases e : x = c'
      · exact .inr (e ▸ hra)
      · exact hap x (by rwa [hrun x e] at hx)
    · rw [ht]
      refine J.stable c m0 i _ st M' hc hb (fun b hb ↦ ?_) hrep.keptOff fun q hq ↦ hsame q (hq.imp id fun h ↦ ⟨hc, h⟩)
      exact (hrep.ghost.1.2.1.2.2 b (hrep.ghost.2.1 _ hc.2.2 b (ht ▸ hb))).1
  case done =>
    rintro c m0 γ on st s ⟨hon, hc, -, hsi, -, -, hb, -⟩
    rw [List.length_replicate] at hb hsi
    obtain ⟨h1, h2, h3, h4, h5⟩ := J.done c m0 _ st hc hb
    exact ⟨⟨hon, h1, h2, h3, h4, h5⟩, hc, hsi⟩
  case finView => exact fun c M M' γ s _ h _ ↦ h
  case finStable =>
    rintro c c' γ γ' M M' s s' ⟨hc, h1⟩ _ ⟨hc', hra, j, rfl⟩ _ _ _ _
    exact ⟨hc, (runLift_other (ne_of_apart hc.1 hc'.1 hra) _ s).trans h1⟩
  case final =>
    intro M γ s cs hr hrest hcell ht hfin hran _
    obtain ⟨K, gs, h1, h2, h3, h3', -, h4⟩ := hr.kept
    obtain ⟨lines', htok, h5, h6, h7, h8⟩ := end_runtime (m := D.ent) E.tls h1 hr.ghost hrest
    refine ⟨cs, gs, lines', ht, fun c hc ↦ ?_, fun c _ c' _ hne ↦ h3' c c' hne, fun hu ↦ ⟨fun w hw ↦ ?_,
      (hr.unused hu).2⟩, h5, fun b hb h ↦ (h6 b hb h).imp (fun h ↦ ?_) id, h7, h8, hr.mono, fun q hq ↦ ?_⟩
    · obtain ⟨h9, h10⟩ := h4 c (hfin c hc).1 (hfin c hc).2
      exact ⟨h9, fun b hb ↦ ⟨(h2 b (h10 b hb)).1, fun w hw ↦ htok w hw ▸ (h2 b (h10 b hb)).2.1 w hw, (h2 b (h10 b hb)).2.2⟩⟩
    · have hs := (E.tls w hw).1
      have hs' := (h5.2.1 w hw).1
      have hsame := (hr.unused hu).2 w hw
      have e2 : (lines' w).2 = (D.lines w).2 := hs'.2.1.2.symm.trans (wordAt_congr hs.2.1 fun i hi ↦
        hsame _ (inRange_add (k := 8) (by unfold scratchCellBytes; omega) (by decide))).2
      have e1 : (lines' w).1.toNat = (D.lines w).1.toNat := hs'.2.2.1.2.symm.trans (wordAt_congr hs.2.2.1 fun i hi ↦
        hsame _ (inRange_add (k := 16) (by unfold scratchCellBytes; omega) (by decide))).2
      exact Prod.ext (BitVec.eq_of_toNat_eq e1) e2
    · obtain ⟨c, -, h9, h10⟩ := h3 b h
      have := J.pos c
      exact List.mem_flatMap.2 ⟨c, hran c (by omega), h10⟩
    · by_cases hc : D.Id q
      · exact hcell q hc
      · refine hr.same q ?_
        rintro ((h | h | h) | h | h | ⟨c, -, h9, h10⟩)
        · exact hq (.inl (.inl h))
        · exact hc h
        · exact hq (.inl (.inr h))
        · exact hq (.inr (.inl h))
        · exact hq (.inr (.inr (.inl h)))
        · exact hq (.inr (.inr (.inr ⟨c, hran c h9, h10⟩)))

/-- **A job whose claims share nothing that one of them writes is safe on the machine**, with `LocalPost` at its END. -/
theorem safe (E : EntryOk D) (J : LocalJob D U A R W Q n B) :
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe D (LocalPost D U A W Q) Inv fp := by
  obtain ⟨Q', h⟩ := (codeSteps E J).safe (Pre := fun _ ↦ True)
    ⟨fun _ ↦ True, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ _ _ ↦ trivial⟩
    trivial (fun _ _ _ ↦ trivial) fun w hw ↦ ⟨D.lines w, (E.tls w hw).1, rfl⟩
  exact ⟨_, _, _, h⟩

end

end LocalJob

/-! ## The post that the race-free jobs' callers use -/

/-- Claims on ranges apart, each writing only its own bytes from its own bytes: run one after the other, each writes what
it writes alone. -/
theorem runClaims_local {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {cell : BitVec 64}
    (hc : Confined eff W R cell) {n T : Nat}
    (hap : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) (d : DataMem) :
    ∀ cs : List Claim, (∀ c ∈ cs, ClaimOf T n c) → cs.Pairwise RangesApart → ∀ e : DataMem,
      (∀ c ∈ cs, ∀ q, R c q ∨ W c q → e.get? q = d.get? q) →
      (∀ q, (∀ c ∈ cs, ¬ W c q) → (runClaims eff cs e).get? q = e.get? q) ∧
        ∀ c ∈ cs, ∀ q, W c q → (runClaims eff cs e).get? q = (eff c d).get? q
  | [], _, _, _, _ => ⟨fun _ _ ↦ rfl, fun _ h ↦ (nomatch h)⟩
  | c :: cs, hof, hp, e, he => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 hp
    have h0 := hof c List.mem_cons_self
    have keep : ∀ c' ∈ cs, ∀ q, R c' q ∨ W c' q → ¬ W c q := fun c' h' q hq hw ↦
      (hap c c' h0 (hof c' (List.mem_cons_of_mem _ h')) (hp1 c' h') q hw).elim fun x y ↦ hq.elim y x
    obtain ⟨ih1, ih2⟩ := runClaims_local hc hap d cs (fun c' h' ↦ hof c' (List.mem_cons_of_mem _ h')) hp2 (eff c e)
      fun c' h' q hq ↦ (hc.1 c e q (keep c' h' q hq)).trans (he c' (List.mem_cons_of_mem _ h') q hq)
    refine ⟨fun q hq ↦ ?_, fun c' h' q hq ↦ ?_⟩
    · exact (ih1 q fun c' h' ↦ hq c' (List.mem_cons_of_mem _ h')).trans (hc.1 c e q (hq c List.mem_cons_self))
    · rcases List.mem_cons.1 h' with rfl | h'
      · refine (ih1 q fun c' h'' hw ↦ keep c' h'' q (.inr hw) hq).trans ?_
        exact hc.2.1 c' e d (fun p hp ↦ he c' List.mem_cons_self p hp) q hq
      · exact ih2 c' h' q hq

/-- **`DrainPost` from the machine's END**, for a job with an effect `eff` whose claims keep no block: `LocalJob`'s fact
is that the claim's bytes hold what `eff` writes from the entry's memory. `Free` is the scratches' cells, and what the pool's threads write. -/
theorem drainPost_of_local [Kraken.Labels] {D : Disp} {U A : Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {γ : Ghost} {m' : MachineData} {Keep : Prop} (hc : Confined eff W R D.cell)
    (hap : ∀ c c', ClaimOf D.T D.job.tasks c → ClaimOf D.T D.job.tasks c' → RangesApart c c' → ∀ q, W c q →
      ¬ W c' q ∧ ¬ R c' q)
    (h : LocalReal D U A W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) γ m'.dmem)
    (hregs : ∀ r, calleeSaved r = true → m'.regs.get64 r = D.m.regs.get64 r) (hdf : m'.df = false) (ha : A) :
    DrainPost D.S D.T D.job D.first eff Eq
      (fun q ↦ (∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∨ LateFree D.σ D.wp D.T D.tbs q) D.rt D.σ D.tbs D.off D.lines
      (fun _ ↦ []) Keep D.m m' := by
  obtain ⟨⟨cs, gs, lines', h1, h2, -, -, h3, h4, h5, -, h6, h7⟩, -⟩ := h
  have hgs : cs.flatMap gs = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc ↦ (h2 c hc).1.1
  rw [hgs] at h4
  obtain ⟨r1, r2⟩ := runClaims_local hc hap D.m.dmem cs h1.claimOf h1.pairwise D.m.dmem fun _ _ _ _ ↦ rfl
  refine ⟨⟨cs, cs, _, γ.rt, lines', h1, .refl _, rfl, fun q hq ↦ ?_, h3, fun _ h ↦ (nomatch h), fun _ ↦ h4, h5⟩,
    ⟨hregs, h6 ha⟩, hdf⟩
  simp only [not_or, not_and, Classical.not_not] at hq
  have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := by
    intro h
    obtain ⟨b, hb, hb', hn, -⟩ := hq.2.2.2 h
    rcases h4 b hb hb' with h | ⟨i, hi, e⟩
    · cases h
    · exact hn i hi e
  by_cases hw : ∃ c ∈ cs, W c q
  · obtain ⟨c, hcs, hw⟩ := hw
    rw [r2 c hcs q hw]
    exact (h2 c hcs).1.2 q hw
  · rw [r1 q fun c hcs h ↦ hw ⟨c, hcs, h⟩]
    refine h7 q ?_
    rintro ((h | h | h | h) | h | h | h)
    · exact hq.1 h
    · exact hq.2.1.1 h
    · exact hq.2.1.2 h
    · exact hq.2.2.1.2 h
    · exact hrt h
    · exact hq.2.2.1.1 h
    · exact hw h

end

end ProverAsm.Runtime
