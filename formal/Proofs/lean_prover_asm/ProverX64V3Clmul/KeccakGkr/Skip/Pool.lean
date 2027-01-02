module

public import ProverX64V3Clmul.KeccakGkr.Skip.Fresh
public import ProverX64V3Clmul.KeccakGkr.Layer.Slot
public import ProverX64V3Clmul.KeccakGkr.Skip.AssemblyClaim
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
public import ProverAsm.Runtime.X64.StageStop
public import ProverAsm.Runtime.X64.CauseDispatch
import ProverAsm.Heavy

/-!
# The skip phase's claims on the pool: their contract (x86-64)

`SkipClmulSkipBlockClosure1`'s dispatch gives each worker a slot, a line of `128` bytes. The worker's first claim fills it with a box (`SkipBlock`, with the headers
of its three weight vectors), the weights and the totals; its later claims work on them. The box holds the weights' addresses, so the slot's blocks are read from the slot and
from the box.

- `SkipIn`: the job's memory at the dispatch's start. `skipSlots`: the workers' slots: a full one holds the totals of the worker's tasks (`SlotHolds`).
- `SkipRuns`: what is to be proved of the closure's code: a claim reads the job's bytes and its worker's number, writes its worker's slot, and stops only where an
  allocation failed (`skipCalls`).
- `skip_dispatch`: the dispatch from it: each worker's slot is empty or holds the totals of the tasks that it ran (`SkipLeft`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64
open ProverAsm.Runtime hiding Placed
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1 (code)

@[expose] public section

/-- The environment without the address of a thread's `WORKER_ID`: each worker has its own. -/
def SkipEnv.noCell (E : SkipEnv) : SkipEnv := { E with cell := E.env }

/-- The bytes that every claim reads, besides its worker's number and slot. -/
abbrev SkipR [Host] (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) : BitVec 64 → Prop :=
  SkipRd E.noCell M (WitLayer.WitFp E.wit V) fun _ ↦ False

/-- **The job's bytes**: those and the slots' lines. -/
abbrev SkipB [Host] (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) : BitVec 64 → Prop :=
  SkipJ E.noCell M (WitLayer.WitFp E.wit V) fun _ ↦ False

/-- The bytes that a claim reads, besides its worker's number. -/
abbrev SkipRs [Host] (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (c : Claim) (q : BitVec 64) : Prop :=
  SkipR E M V q ∨ InRange (slotAddr E c.worker) 32 q

/-- The state of a new slot: `SkipBlock::new`, and zero totals. -/
def SkipModel.fresh (M : SkipModel) : SkipBlock × (ℕ → ℕ → BitVec 64) := (SkipBlock.new M.ws, fun _ _ ↦ 0#64)

/-- **A claim on a slot's state**: `skipTask` on each of its tasks, in order. -/
def SkipModel.claim (M : SkipModel) (st : SkipBlock × (ℕ → ℕ → BitVec 64)) (c : Claim) : SkipBlock × (ℕ → ℕ → BitVec 64) :=
  (List.range' c.start (c.stop - c.start)).foldl (skipTask M.W M.step M.blocks M.gs) st

/-- A slot's state after the claims `ks`. -/
def SkipModel.after (M : SkipModel) (ks : List Claim) : SkipBlock × (ℕ → ℕ → BitVec 64) := ks.foldl M.claim M.fresh

/-- **A full slot holds the state `st`**: its words the box, `65`, the totals and `65`; the box's headers of the weights, each of capacity and length `1600`; the weights' and
the totals' words. Its blocks are apart and do not wrap around, the box is `32`-aligned, and they are off the runtime's GOT slots. The box's other bytes are no state: a task writes them before it reads them. -/
structure SlotHolds [Kraken.Labels] (E : SkipEnv) (w : Nat) (st : SkipBlock × (ℕ → ℕ → BitVec 64)) (d : DataMem) : Prop where
  words : WordsAt d (slotAddr E w) 4 fun t ↦ [(slotPlace d E w).box, 65#64, (slotPlace d E w).buf, 65#64].getD t 0
  hdr : ∀ c < 3, WordAt d (hdrAddr (slotPlace d E w).box c 0) 8 1600 ∧ WordAt d (hdrAddr (slotPlace d E w).box c 1) 8 ((slotPlace d E w).wb c).toNat ∧
    WordAt d (hdrAddr (slotPlace d E w).box c 2) 8 1600
  weights : ∀ c < 3, ∀ j < 1600, WordAt d ((slotPlace d E w).wb c + BitVec.ofNat 64 (8 * j)) 8 ((st.1.weights c).getD j 0).toNat
  tot : ∀ i < 65, TotAt d (slotPlace d E w).buf i (st.2 i)
  apart : (slotPlace d E w).blocks.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  noWrap : ∀ b ∈ (slotPlace d E w).blocks, NoWrap b.1 b.2
  align : (slotPlace d E w).box.toNat % 32 = 0
  got : ∀ b ∈ (slotPlace d E w).blocks, GotApart b.1 b.2

open Classical in
/-- **The workers' slots**: an empty one holds no block; a full one holds its box, its weights and its totals, and the state after the worker's claims. -/
noncomputable def skipSlots [Kraken.Labels] (E : SkipEnv) (M : SkipModel) : Slots where
  V w := InRange (slotAddr E w) 32
  H w d := if SlotFull d E w then (slotPlace d E w).blocks else []
  I w ks d := (ks = [] → ¬ SlotFull d E w) ∧ (ks ≠ [] → SlotFull d E w ∧ SlotHolds E w (M.after ks) d)

/-- **The job at the dispatch's start**, with `S` bytes of stack for a claim and `S'` for what it calls: the job's invariant, with the witness `V`; the slots are empty; each
task's block is one that the witness has; the runtime's GOT slots are apart from each other and from the job's bytes. -/
structure SkipIn [Host] (rt : Runtime) (S S' : Nat) (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (d : DataMem) : Prop where
  room : closure1Frame + S' ≤ S
  budget : rt.budget ≤ S'
  call : 16 ≤ S'
  inv : SkipInv E M (WitLayer.WitAt E.wit V) (WitLayer.WitFp E.wit V) (fun _ ↦ False) d
  empty : SlotsEmpty E M d
  fit : M.tasks < 2 ^ 64
  blocks : M.blocks = WitLayer.blocksOf V
  has : ∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, WitLayer.HasBlock V ((M.W.rounds M.step).getD s 0) g
  tls : E.tlsIndex = addrOf workerIdTlsIndexLabel
  gotApart : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8
  got : ∀ q, SkipB E M V q → GotApart q 1

/-- **What is to be proved of the closure**: placed at `k`, with `Witness::layer` at `kL`, its claims walk as `ClaimRunSlots` says: a claim reads the job's bytes and its
worker's number, writes its worker's slot, and stops only as `skipCalls` says. Its run ends a segment at `__tls_get_addr` and at each allocation of a new slot. -/
def SkipRuns : Prop := ∀ [Host] {k kL S S' : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {cell vt : BitVec 64} {stop : MachineState → Prop} {e : DataMem},
  Placed code k → Placed WitnessLayer.code kL → (∀ s, SkipStop k s → stop s) → ∀ {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV}, SkipIn rt S S' E M V e →
    ∃ N, ClaimRunSlots rt S M.T tbs True (skipJob E M vt) cell (SkipB E M V) (skipSlots E M) (SkipRs E M V) (fun c ↦ InRange (slotAddr E c.worker) 32)
      (fun _ _ _ ↦ True) N stop e

/-- Where the job's bytes lie: mapped, off what the pool and the runtime own, and the slots not in what the dispatch keeps fixed. -/
def SkipPlace [Host] (E : SkipEnv) (M : SkipModel) (V : WitLayer.WitV) (D : Disp) : Prop :=
  (∀ q, SkipB E M V q → (D.m.dmem.get? q).isSome ∧ ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q) ∧
    ∀ q, InRange E.slots (128 * M.T) q → ¬ D.Fixed q

/-- **What the job leaves** in the memory `d` when the site's wait is over, for the dispatch `D`: there are claims `cs` that tile the tasks, so that worker `w`'s slot is
empty if it ran none of them, and else holds the state after the tasks of its own, in their order. The full slots' blocks are live blocks in memory that the runtime could hand
out at the dispatch's start; no two slots share one, and none is a worker's scratch line. -/
def SkipLeft [Host] (E : SkipEnv) (M : SkipModel) (D : Disp) (d : DataMem) : Prop :=
  ∃ cs γ, Tiles D.T 0 M.tasks cs ∧
    (∀ w < D.T, (skipSlots E M).I w (cs.filter (·.worker == w)) d ∧ ∀ b ∈ (skipSlots E M).H w d, b ∈ γ.rt.live ∧
      (∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.m.dmem q) ∧ (∀ w' < D.T, w' ≠ w → b ∉ (skipSlots E M).H w' d) ∧ ∀ w' < D.T, b ∉ lineTok (D.lines w')) ∧
    LocalReal D False (fun c ↦ InRange (slotAddr E c.worker) 32) (fun _ _ _ ↦ True) γ d

end

public section

section
variable {E : SkipEnv} {M : SkipModel} {d d' : DataMem} {w : Nat}

/-- A slot's word is in its line. -/
theorem slotWord_eq (h : ∀ q, InRange (slotAddr E w) 32 q → d'.get? q = d.get? q) {o : Nat} (ho : o + 8 ≤ 32) :
    wordAt d' (slotAddr E w + BitVec.ofNat 64 o) = wordAt d (slotAddr E w + BitVec.ofNat 64 o) :=
  wordAt_eq_of_agree fun i hi ↦ h _ (inRange_off (by omega) (by decide))

theorem slotFull_eq (h : ∀ q, InRange (slotAddr E w) 32 q → d'.get? q = d.get? q) : SlotFull d' E w ↔ SlotFull d E w := by
  unfold SlotFull
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slotWord_eq h (by decide)]

theorem slotBox_eq (h : ∀ q, InRange (slotAddr E w) 32 q → d'.get? q = d.get? q) : (slotPlace d' E w).box = (slotPlace d E w).box ∧
    (slotPlace d' E w).buf = (slotPlace d E w).buf := by
  have h0 := slotWord_eq h (o := 0) (by decide)
  rw [BitVec.add_zero] at h0
  exact ⟨h0, slotWord_eq h (o := 16) (by decide)⟩

theorem boxHdr_in {b q : BitVec 64} (h : InRange (b + 30016#64) 96 q) : InRange b 30112 q := by
  unfold InRange at h ⊢
  bv_omega

theorem hdr_in {b : BitVec 64} {c t i : Nat} (hc : c < 3) (ht : t < 3) (hi : i < 8) : InRange (b + 30016#64) 96 (hdrAddr b c t + BitVec.ofNat 64 i) := by
  rw [hdrAddr_eq]
  exact inRange_off (by omega) (by decide)

/-- **A slot's blocks** are read from its line and its box's headers. -/
theorem slotBlocks_eq (h : ∀ q, InRange (slotAddr E w) 32 q → d'.get? q = d.get? q)
    (hb : ∀ q, InRange ((slotPlace d E w).box + 30016#64) 96 q → d'.get? q = d.get? q) :
    (∀ k < 3, (slotPlace d' E w).wb k = (slotPlace d E w).wb k) ∧ (slotPlace d' E w).blocks = (slotPlace d E w).blocks := by
  obtain ⟨h1, h2⟩ := slotBox_eq h
  have hw : ∀ k < 3, (slotPlace d' E w).wb k = (slotPlace d E w).wb k := fun k hk ↦ by
    show wordAt d' (hdrAddr (slotPlace d' E w).box k 1) = wordAt d (hdrAddr (slotPlace d E w).box k 1)
    rw [h1]
    exact wordAt_eq_of_agree fun i hi ↦ hb _ (hdr_in hk (by decide) hi)
  refine ⟨hw, ?_⟩
  simp only [Place.blocks]
  rw [h1, h2, hw 0 (by decide), hw 1 (by decide), hw 2 (by decide)]

theorem skipSlots_full [Host] (h : SlotFull d E w) : (skipSlots E M).H w d = (slotPlace d E w).blocks := ite_eq_left h

theorem skipSlots_empty [Host] (h : ¬ SlotFull d E w) : (skipSlots E M).H w d = [] := ite_eq_right h

/-- A word that a full slot's facts speak of, in a memory with the same line and blocks. -/
theorem SlotHolds.congr [Host] {st : SkipBlock × (ℕ → ℕ → BitVec 64)} (h : SlotHolds E w st d) (hV : ∀ q, InRange (slotAddr E w) 32 q → d'.get? q = d.get? q)
    (hb : ∀ q, InWords (slotPlace d E w).blocks q → d'.get? q = d.get? q) : SlotHolds E w st d' := by
  have box := fun q hq ↦ hb q ⟨_, mem_blocks_box _, hq⟩
  obtain ⟨e1, e2⟩ := slotBox_eq hV
  obtain ⟨e3, e4⟩ := slotBlocks_eq hV fun q hq ↦ box q (boxHdr_in hq)
  have hh : ∀ c < 3, ∀ t < 3, ∀ {v}, WordAt d (hdrAddr (slotPlace d E w).box c t) 8 v → WordAt d' (hdrAddr (slotPlace d E w).box c t) 8 v := fun c hc t ht _ h ↦
    h.of_agree fun i hi ↦ box _ (boxHdr_in (hdr_in hc ht hi))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2]
    exact fun t ht ↦ (h.words t ht).of_agree fun i hi ↦ hV _ (inRange_off (by omega) (by decide))
  · rw [e1]
    exact fun c hc ↦ ⟨hh c hc 0 (by decide) (h.hdr c hc).1, by rw [e3 c hc]; exact hh c hc 1 (by decide) (h.hdr c hc).2.1, hh c hc 2 (by decide) (h.hdr c hc).2.2⟩
  · intro c hc j hj
    rw [e3 c hc]
    exact (h.weights c hc j hj).of_agree fun i hi ↦ hb _ ⟨_, mem_blocks_wb _ hc, show InRange ((slotPlace d E w).wb c) 12800 _ from inRange_off (by omega) (by decide)⟩
  · rw [e2]
    exact fun i hi t ht ↦ (h.tot i hi t ht).of_agree fun j hj ↦ hb _ ⟨_, mem_blocks_buf _, show InRange (slotPlace d E w).buf 3640 _ from inRange_off (by omega) (by decide)⟩
  · rw [e4]; exact h.apart
  · rw [e4]; exact h.noWrap
  · rw [e1]; exact h.align
  · rw [e4]; exact h.got

end

section
variable [Host] {rt : Runtime} {S S' : Nat} {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV} {d : DataMem}

/-- The environment without the worker's cell reads fewer bytes. -/
theorem SkipRd.ofNoCell {WitFp Keep : BitVec 64 → Prop} {p : BitVec 64} (h : SkipRd E.noCell M WitFp Keep p) : SkipRd E M WitFp Keep p := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr (.inl h))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))), .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))), .env (by show InRange E.env 16 p; have h : InRange E.env 8 p := h; unfold InRange at h ⊢; omega),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))]

/-- **The invariant without the worker's cell**, where every slot is empty. -/
theorem SkipInv.noCell {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop} (h : SkipInv E M WitInv WitFp Keep d) (he : SlotsEmpty E M d) :
    SkipInv E.noCell M WitInv WitFp Keep d := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, -⟩ := h.noWrap
  exact
    { env := h.env, view := h.view, run := h.run, initS := h.initS, fold := h.fold, written := h.written, nb := h.nb, layer := h.layer, groupsV := h.groupsV, tls := h.tls
      weights := h.weights, rounds := h.rounds, groups := h.groups, wit := h.wit, consts := h.consts, enough := h.enough, writtenLe := h.writtenLe, rowsIn := h.rowsIn
      mapped := fun p hp ↦ h.mapped p hp.ofNoCell
      noWrap := ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, by
        show NoWrap E.env 8
        unfold NoWrap at n1 ⊢
        omega⟩
      slotsMapped := h.slotsMapped
      slotsApart := fun p hp hR ↦ h.slotsApart p hp hR.ofNoCell
      slotsWf := fun i hi hf ↦ absurd hf (he i hi)
      slotsApartEach := fun i hi _ _ _ hf ↦ absurd hf (he i hi) }

theorem SkipIn.slotsNw (h : SkipIn rt S S' E M V d) : E.slots.toNat + 128 * M.T ≤ 2 ^ 64 := h.inv.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A slot, as numbers. -/
theorem SkipIn.line_iff (h : SkipIn rt S S' E M V d) {w : Nat} (hw : w < M.T) {q : BitVec 64} : InRange (slotAddr E w) 32 q ↔
    E.slots.toNat + 128 * w ≤ q.toNat ∧ q.toNat < E.slots.toNat + 128 * w + 32 := by
  have h1 := h.slotsNw
  have e : (slotAddr E w).toNat = E.slots.toNat + 128 * w := Sym.toNat_add_ofNat _ _ (show E.slots.toNat + 128 * w < 2 ^ 64 by omega)
  rw [Sym.inRange_iff (by rw [e]; omega), e]

theorem SkipIn.line_slots (h : SkipIn rt S S' E M V d) {w : Nat} (hw : w < M.T) {q : BitVec 64} (hq : InRange (slotAddr E w) 32 q) :
    InRange E.slots (128 * M.T) q := by
  have := (h.line_iff hw).1 hq
  refine (Sym.inRange_iff h.slotsNw).2 ?_
  omega

/-- **The claims share nothing but their worker's slot.** -/
theorem SkipIn.use (h : SkipIn rt S S' E M V d) : SlotUse M.T M.tasks (SkipB E M V) (skipSlots E M) (SkipRs E M V) (fun c ↦ InRange (slotAddr E c.worker) 32)
    (fun _ _ _ ↦ True) d where
  apart c c' hc hc' _ q h1 h2 := by
    have same : InRange (slotAddr E c'.worker) 32 q → c.worker = c'.worker := fun h2 ↦ by
      have h1' := (h.line_iff hc.2.2).1 h1
      have h2' := (h.line_iff hc'.2.2).1 h2
      omega
    rcases h2 with h2 | h2 | h2
    · exact ⟨same h2, h1⟩
    · exact absurd h2.ofNoCell (h.inv.slotsApart q (h.line_slots hc.2.2 h1))
    · exact ⟨same h2, h1⟩
  mine c w q hc hw h1 h2 := by
    have h1' := (h.line_iff hc.2.2).1 h1
    have h2' := (h.line_iff hw).1 h2
    omega
  sub _ _ _ h := h
  slot w q hw hq := .inr (h.line_slots hw hq)
  frame _ _ _ _ _ _ _ := trivial
  blocks w d d' ha := by
    have hV := fun q hq ↦ ha q (.inl hq)
    by_cases hf : SlotFull d E w
    · rw [skipSlots_full hf] at ha ⊢
      rw [skipSlots_full ((slotFull_eq hV).2 hf)]
      exact (slotBlocks_eq hV fun q hq ↦ ha q (.inr ⟨_, mem_blocks_box _, boxHdr_in hq⟩)).2
    · rw [skipSlots_empty hf, skipSlots_empty fun h ↦ hf ((slotFull_eq hV).1 h)]
  stay w d₀ d d' h1 ha := by
    have hV := fun q hq ↦ ha q (.inl hq)
    by_cases hf₀ : SlotFull d₀ E w
    · rw [skipSlots_full hf₀] at h1 ha ⊢
      have hf : SlotFull d E w := by
        by_contra hf
        have := h1 _ (mem_blocks_box _)
        rw [skipSlots_empty hf] at this
        cases this
      rw [skipSlots_full hf] at h1
      have e : (slotPlace d E w).box = (slotPlace d₀ E w).box := by
        have := h1 _ (mem_blocks_box _)
        simp [Place.blocks, boxBytes, wBytes, totBytes] at this
        exact this.symm
      rw [skipSlots_full ((slotFull_eq hV).2 hf), (slotBlocks_eq hV fun q hq ↦ ha q (.inr ⟨_, mem_blocks_box _, boxHdr_in (e ▸ hq)⟩)).2]
      exact h1
    · rw [skipSlots_empty hf₀]
      exact fun _ h ↦ (nomatch h)
  keep w ks d d' hI ha := by
    have hV := fun q hq ↦ ha q (.inl hq)
    refine ⟨fun hk h ↦ hI.1 hk ((slotFull_eq hV).1 h), fun hk ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hI.2 hk
    rw [skipSlots_full h1] at ha
    exact ⟨(slotFull_eq hV).2 h1, h2.congr hV fun q hq ↦ ha q (.inr hq)⟩
  init w hw := ⟨skipSlots_empty (h.empty w hw), fun _ ↦ h.empty w hw, fun h ↦ absurd rfl h⟩

end

section
variable [Host] {k kL S S' off : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {vt cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- The job does not name the cause of a refused request. -/
theorem SkipInv.because {E : SkipEnv} {M : SkipModel} {WI : DataMem → Prop} {WF Kp : BitVec 64 → Prop} {d : DataMem} (h : SkipInv E M WI WF Kp d) (short : Prop) : @SkipInv (Host.because short) E M WI WF Kp d := by
  because_of h at short

theorem SkipIn.because {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV} {e : DataMem} (h : SkipIn rt S S' E M V e) (short : Prop) : @SkipIn (Host.because short) rt S S' E M V e :=
  @SkipIn.mk (Host.because short) _ _ _ _ _ _ _ h.room h.budget h.call (h.inv.because short) h.empty h.fit h.blocks h.has h.tls h.gotApart h.got

/-- The claims' walk for each cause of a refused request. -/
theorem skip_each (hruns : SkipRuns) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) (hst : ∀ s, SkipStop k s → stop s) {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV} {e : DataMem}
    (h : SkipIn rt S S' E M V e) {J : Job} (hJ : J = skipJob E M vt) {K : Slots} (hK : K = skipSlots E M) {B : BitVec 64 → Prop} (hB : B = SkipB E M V) {R : Claim → BitVec 64 → Prop} (hR : R = SkipRs E M V) :
    EachCause (fun h s ↦ ∃ N, @ClaimRunSlots h rt S M.T tbs True J cell B K R (fun c ↦ InRange (slotAddr E c.worker) 32) (fun _ _ _ ↦ True) N s e) stop := by
  subst hJ hK hB hR
  exact ⟨_, (CauseStops.null (calls := fun h ↦ @skipCalls h k) (fun h ↦ @skip_allocExits h k) fun short hs ↦ .cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons (LibSite.vecTo short hs) (.cons ⟨rfl, fun _ h ↦ h, fun _ h ↦ ⟨h.1, hs h.2⟩⟩ (.cons (LibSite.vecTo short hs) .nil))))).mono hst, fun short ↦ by
    obtain ⟨N, hN⟩ := @hruns (Host.because short) k kL S S' rt tbs cell vt _ e hp hpL (fun _ h ↦ h) E M V (h.because short)
    exact ⟨N, hN⟩⟩

/-- **The skip phase's dispatch**, from its claims' walk: a claim stops, or the site is at `out` in a state of `I`, the wait over, and the workers' totals are done
(`SkipLeft`). -/
theorem skip_dispatch (hruns : SkipRuns) (hp : Placed code k) (hpL : Placed WitnessLayer.code kL) (hst : ∀ s, SkipStop k s → stop s)
    {E : SkipEnv} {M : SkipModel} {V : WitLayer.WitV} (h : SkipIn rt S S' E M V m.dmem) (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S M.T tbs off (skipJob E M vt) cell σ lines wp o m slot priv out J₀ I stop)
    (hJ : ∀ stk mem, SkipPlace E M V (dispOf rt S M.T tbs off (skipJob E M vt) cell σ lines 0 m slot priv stop stk mem))
    (hhu : HoleUnmapped m.dmem) (hnw : ∀ w < M.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      SkipLeft E M (dispOf rt S M.T tbs off (skipJob E M vt) cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) st.data.dmem) o := by
  refine (ClaimRunSlots.dispatch_some hd hA (skip_each hruns hp hpL hst h rfl rfl rfl rfl) h.use (fun stk mem ↦ ?_) hhu fun _ ↦ hnw).mono fun st hs ↦ hs.imp_right fun ⟨h1, h2, h3, γ, h4⟩ ↦ ⟨h1, h2, h3, ?_⟩
  · obtain ⟨P1, P2⟩ := hJ stk mem
    refine ⟨fun q hq ↦ (P1 q hq).1, fun q hq ↦ (P1 q hq).2, fun c q hc hq ↦ .inl (hq.imp_right (h.line_slots hc.2.2)), fun c q hc hq ↦ ?_⟩
    have := h.line_slots hc.2.2 hq
    exact ⟨.inr this, P2 q this⟩
  · obtain ⟨cs, h5, h6, h7⟩ := h4.outS
    exact ⟨cs, γ, h5, h6, h7⟩

#guard_axioms skip_dispatch

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
