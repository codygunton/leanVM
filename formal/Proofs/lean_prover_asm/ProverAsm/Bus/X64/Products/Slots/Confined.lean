module

public import ProverAsm.Bus.X64.Products.Confined
public import ProverAsm.Bus.X64.Products.Slots.Admissible
public import ProverAsm.Bus.X64.Products.Slots.Contract
public import ProverAsm.Runtime.X64.DrainCause
import ProverAsm.Heavy

/-!
# A `drain_into_slots` job's claims, confined

`SlotRunIn`: the contract of `SlotJobSpec` in the form that a dispatch over the threads takes (`ClaimRunSlots`): each instruction of a claim reads only the job's
words, the `tls_index`, the constants, the closure's inputs, the GOT slots, its worker's number and the claim's own bytes, and writes only its worker's slot, its
tasks' outputs and its stack. One segment ends before the last: at the call of `__tls_get_addr`. No claim stops.

- `SlotView.keep`: a worker's slot after its claims `ks` is as `slotEff` leaves it, one claim after the other, from the memory at the dispatch's start.
- `RmsRunIn`, `FamsRunIn`, `VMessageRunIn`, `VFoldRunIn`: the four jobs, with the parameters of `RmsJobSpec` and the others.
- `SlotRunIn.dispatch`: what the dispatch leaves: the memory of the claims' effects (`slotJobEff`, as `SlotJobSpec` states it), one after the other.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Gkr
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Balance

@[expose] public section

namespace SlotView

/-- What a claim reads besides its own bytes, its worker's number and the GOT slots: the job's words, the `tls_index`, the constants, the closure's inputs. -/
def Rd [Kraken.Labels] (y : SlotView) (inputs : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  (∃ w ∈ y.words, InRange w.1 8 q) ∨ InRange (addrOf tlsIndex) 16 q ∨ RodataBytes q ∨ inputs q

/-- The job's bytes. -/
def Bytes [Kraken.Labels] (y : SlotView) (inputs W : BitVec 64 → Prop) (q : BitVec 64) : Prop := y.Slots q ∨ y.Rd inputs q ∨ W q

/-- **The job's memory at the dispatch's start**, and how its bytes lie: no claim writes what a claim reads, and no output is in a slot. -/
def Good [Kraken.Labels] (y : SlotView) (P : DataMem → Prop) (inputs W : BitVec 64 → Prop) (d : DataMem) : Prop :=
  y.Inv d ∧ RodataIn d ∧ Reads inputs P d ∧ (∀ q, y.Rd inputs q → ¬ y.Slots q ∧ ¬ W q) ∧ ∀ q, W q → ¬ y.Slots q

/-- **The workers' slots**: no block, and in each what `slotEff` leaves of the worker's claims, from the memory `e` at the dispatch's start. -/
def keep (y : SlotView) (val : Nat → List E) (e : DataMem) : ProverAsm.Runtime.Slots where
  V := y.SlotB
  H _ _ := []
  I w ks d := ∀ q, y.SlotB w q → d.get? q = (ks.foldl (fun d c ↦ y.slotEff val c d) e).get? q

end SlotView

/-- The bytes that a claim writes: its worker's slot and its tasks' outputs. -/
def slotOutW (y : SlotView) (outs : Nat → List (BitVec 64 × Nat)) : Claim → BitVec 64 → Prop := slotW y fun i ↦ InRegions (outs i)

/-- What a claim leaves outside its slot: its tasks' outputs, and no block. -/
def OutsDone (out : Nat → DataMem → DataMem) (outs : Nat → List (BitVec 64 × Nat)) (e : DataMem) (c : Claim) (bs : List (BitVec 64 × Nat))
    (d : DataMem) : Prop :=
  bs = [] ∧ ∀ q, (∃ i, c.start ≤ i ∧ i < c.stop ∧ InRegions (outs i) q) → d.get? q = (loopEff out c e).get? q

/-- **A `drain_into_slots` job's claims, confined** (`SlotJobSpec`'s parameters, with the regions `outs i` that task `i` writes), for any set of stops. -/
def SlotRunInAt [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (i : Fin 6) (y : SlotView) (vt : BitVec 64) (tasks : Nat) (P : DataMem → Prop)
    (inputs : BitVec 64 → Prop) (val : Nat → List E) (out : Nat → DataMem → DataMem) (outs : Nat → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) : Prop :=
  ∀ tbs stop e, y.Good P inputs W e → GotOff (y.Bytes inputs W) →
    ClaimRunSlots rt S y.T tbs True ⟨y.data, vt, tasks, Kraken.label! (trampoline i)⟩ cell (y.Bytes inputs W) (y.keep val e)
      (fun _ ↦ y.Rd inputs) (slotOutW y outs) (OutsDone out outs e) (fun _ ↦ 1) stop e

/-- **`SlotRunInAt` for each cause of a refused request**, as the contract of the pool takes it. The claims ask for no memory. -/
def SlotRunIn [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (i : Fin 6) (y : SlotView) (vt : BitVec 64) (tasks : Nat) (P : DataMem → Prop)
    (inputs : BitVec 64 → Prop) (val : Nat → List E) (out : Nat → DataMem → DataMem) (outs : Nat → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) : Prop :=
  ∀ short : Prop, @SlotRunInAt (Host.because short) rt S cell i y vt tasks P inputs val out outs W

/-- **`round_message_scalar`'s job, confined** (`RmsJobSpec`). -/
def RmsRunIn [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : SlotView) vt R fullPairs identity eq values inputs, y.stride = 128 → y.k = 4 →
    Sorted identity → eq.loBits < 64 → 8 * fullPairs ≤ values.size → 0 < R →
    R ≤ 2 ^ 10 → 24 * values.size < 2 ^ 63 → EqCovers eq fullPairs →
    SlotRunIn rt S cell 1 y vt ((fullPairs + R - 1) / R)
      (fun d ↦ RmsEnvAt inputs d y.env R fullPairs identity eq values) inputs
      (fun i ↦ List.ofFn (rmsWindow R fullPairs identity eq values i)) (fun _ d ↦ d) (fun _ ↦ []) (fun _ ↦ False)

/-- **`fold_and_message_scalar`'s job, confined** (`FamsJobSpec`). -/
def FamsRunIn [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : SlotView) vt pairs rows identity values r identityPairs eq dst inputs, y.stride = 128 → y.k = 4 →
    Sorted identity → Sorted identityPairs → dst.toNat % 8 = 0 → eq.loBits < 64 →
    pairs = (rows + 1) / 2 → rows = (values.size / 4 + 1) / 2 → 24 * values.size < 2 ^ 63 →
    NoWrap dst (24 * (4 * rows)) → EqCovers eq pairs →
    let task := LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs
    SlotRunIn rt S cell 2 y vt ((pairs + 15) / 16)
      (fun d ↦ FamsEnvAt inputs d y.env pairs rows identity values r identityPairs eq dst) inputs
      (fun i ↦ List.ofFn (task i).2)
      (fun i d ↦ putBytes d (off dst (3072 * i)) ((task i).1.toList.flatMap E.toBytes))
      (fun i ↦ [famsOut dst r eq values rows pairs identity identityPairs i]) (famsRows dst rows)

/-- **`vertical::message`'s job, confined** (`VMessageJobSpec`). -/
def VMessageRunIn [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : SlotView) vt values ones eq inputs, y.stride = 128 → y.k = 4 → 24 * values.size < 2 ^ 63 →
    EqFits eq ((values.size + 63) / 64) → Sorted ones → LoFits eq ((values.size + 63) / 64) →
    SlotRunIn rt S cell 3 y vt (((values.size + 63) / 64 + Vertical.TASK - 1) / Vertical.TASK)
      (fun d ↦ VMessageEnvAt inputs d y.env values ones eq) inputs
      (fun i ↦ List.ofFn (Vertical.messageTask values ones eq i)) (fun _ d ↦ d) (fun _ ↦ []) (fun _ ↦ False)

/-- **`vertical::fold`'s job, confined** (`VFoldJobSpec`). -/
def VFoldRunIn [Host] (enc : GroupEnc) (rt : Runtime) (S : Nat) (cell : BitVec 64) : Prop :=
  ∀ (y : SlotView) vt inputs r eq dst inp, y.stride = 384 → y.k = 12 →
    (∀ t : Fin 3, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t)) → (∀ t, (dst t).toNat % 32 = 0) →
    (∀ t, EqFits eq (Vertical.nOutOf inputs t)) → (∀ t, VInputOk (inputs t)) →
    (∀ t, LoFits eq (Vertical.nOutOf inputs t)) →
    SlotRunIn rt S cell 0 y vt (vfoldTasks (vNOut inputs)).length
      (fun d ↦ VFoldEnvAt inp d y.env inputs r eq dst) inp
      (fun i ↦ (List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t))
      (fun i d ↦ (vfoldGroups inputs i).foldl (fun d j ↦
        putBytes d (vfoldOut dst j).1 (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) d)
      (fun i ↦ (vfoldGroups inputs i).map (vfoldOut dst)) (vfoldW inputs dst)

/-- Different tasks' outputs are apart. -/
def OutsSplit (tasks : Nat) (outs : Nat → List (BitVec 64 × Nat)) : Prop :=
  ∀ i < tasks, ∀ j < tasks, i ≠ j → ∀ q, InRegions (outs i) q → ¬ InRegions (outs j) q

end

public section

/-! ## The claims' effects, one after the other -/

section
variable {out : Nat → DataMem → DataMem} {outW : Nat → BitVec 64 → Prop}

private theorem foldl_in (h : OutLocal out outW) (p : BitVec 64) : ∀ (l : List Nat) (d d' : DataMem), (∃ i ∈ l, outW i p) →
    (l.foldl (fun d i ↦ out i d) d).get? p = (l.foldl (fun d i ↦ out i d) d').get? p
  | [], _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | i :: l, d, d', hp => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hl : ∃ j ∈ l, outW j p
    · exact foldl_in h p l _ _ hl
    · have hn : ∀ j ∈ l, ¬ outW j p := fun j hj hw ↦ hl ⟨j, hj, hw⟩
      rw [foldl_same h p l _ hn, foldl_same h p l _ hn]
      obtain ⟨j, hj, hw⟩ := hp
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h.fixed j d d' p hw
      · exact absurd hw (hn j hj)

/-- **What a claim's tasks write does not depend on memory.** -/
theorem loopEff_in (h : OutLocal out outW) (c : Claim) (d d' : DataMem) {p : BitVec 64} (hp : ∃ i, c.start ≤ i ∧ i < c.stop ∧ outW i p) :
    (loopEff out c d).get? p = (loopEff out c d').get? p := by
  obtain ⟨i, h1, h2, h3⟩ := hp
  exact foldl_in h p _ d d' ⟨i, by rw [List.mem_range'_1]; omega, h3⟩

end

variable {y : SlotView} {tasks : Nat} {W : BitVec 64 → Prop} {val : Nat → List E} {out : Nat → DataMem → DataMem}
  {outs : Nat → List (BitVec 64 × Nat)} {Q : Nat → DataMem → Prop}

/-- The task of a claim's output is one of the job's. -/
private theorem out_lt {c : Claim} (hc : ClaimOf y.T tasks c) {q : BitVec 64} (h : ∃ i, c.start ≤ i ∧ i < c.stop ∧ InRegions (outs i) q) :
    ∃ i < tasks, c.start ≤ i ∧ i < c.stop ∧ InRegions (outs i) q := by
  obtain ⟨i, h1, h2, h3⟩ := h
  exact ⟨i, by have := hc.2.1; omega, h1, h2, h3⟩

section
variable (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64) (hok : OutsOk y tasks W val out outs Q)
  (hWs : ∀ q, W q → ¬ y.Slots q) (hsp : OutsSplit tasks outs)

include hst hnw hok hWs hsp

/-- **Two claims meet only in their worker's slot.** -/
theorem slotOutW_apart {c c' : Claim} (hc : ClaimOf y.T tasks c) (hc' : ClaimOf y.T tasks c') (hcc : RangesApart c c') {q : BitVec 64}
    (h : slotOutW y outs c q) (h' : slotOutW y outs c' q) : c.worker = c'.worker ∧ y.SlotB c.worker q := by
  rcases h with h | h <;> rcases h' with h' | h'
  · refine ⟨Classical.byContradiction fun hne ↦ SlotView.slotB_apart hst hnw hc.2.2 hc'.2.2 hne h h', h⟩
  · obtain ⟨i, hi, -, -, h'⟩ := out_lt hc' h'
    exact absurd (SlotView.slotB_in hst hc.2.2 h) (hWs q (hok.inW i hi q h'))
  · obtain ⟨i, hi, -, -, h⟩ := out_lt hc h
    exact absurd (SlotView.slotB_in hst hc'.2.2 h') (hWs q (hok.inW i hi q h))
  · obtain ⟨i, hi, h1, h2, h⟩ := out_lt hc h
    obtain ⟨j, hj, h1', h2', h'⟩ := out_lt hc' h'
    exact absurd h' (hsp i hi j hj (by rcases hcc with h | h <;> omega) q h)

/-- **The outputs of a claim, after all claims.** -/
theorem runClaims_outs (e : DataMem) : ∀ (cs : List Claim) (d : DataMem), (∀ c ∈ cs, ClaimOf y.T tasks c) → cs.Pairwise RangesApart → ∀ c ∈ cs, ∀ q,
    (∃ i, c.start ≤ i ∧ i < c.stop ∧ InRegions (outs i) q) → (runClaims (slotJobEff y val out) cs d).get? q = (loopEff out c e).get? q
  | [], _, _, _, _, hc, _, _ => absurd hc List.not_mem_nil
  | k :: cs, d, hcs, hp, c, hc, q, hq => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    have hk := hcs k List.mem_cons_self
    rw [runClaims]
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨i, hi, -, -, hi'⟩ := out_lt hk hq
      have hns : ¬ y.Slots q := hWs q (hok.inW i hi q hi')
      have hk8 := k_lt hst hnw hk.2.2
      rw [runClaims_off (W := slotOutW y outs) (fun c d q h ↦ slotJobEff_same hk8 hok.loc c d h) cs _ fun k' hk' h ↦ hns (SlotView.slotB_in hst hk.2.2
        (slotOutW_apart hst hnw hok hWs hsp hk (hcs k' (List.mem_cons_of_mem _ hk')) (hp1 k' hk') (.inr hq) h).2)]
      unfold slotJobEff
      rw [SlotView.slotEff_same hk8 _ _ _ fun h ↦ hns (SlotView.slotB_in hst hk.2.2 h)]
      exact loopEff_in hok.loc c d e hq
    · exact runClaims_outs e cs _ (fun k hk ↦ hcs k (List.mem_cons_of_mem _ hk)) hp2 c hc q hq

omit hsp in
/-- **A worker's slot, after all claims**: what its own claims leave. -/
theorem runClaims_slot {w : Nat} (hw : w < y.T) : ∀ (cs : List Claim) (d e : DataMem), (∀ c ∈ cs, ClaimOf y.T tasks c) →
    (∀ q, y.SlotB w q → d.get? q = e.get? q) → ∀ q, y.SlotB w q →
      (runClaims (slotJobEff y val out) cs d).get? q = ((cs.filter (·.worker == w)).foldl (fun d c ↦ y.slotEff val c d) e).get? q
  | [], _, _, _, he, q, hq => he q hq
  | k :: cs, d, e, hcs, he, q, hq => by
    have hk := hcs k List.mem_cons_self
    have hcs' : ∀ c ∈ cs, ClaimOf y.T tasks c := fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc)
    have hk8 := k_lt hst hnw hk.2.2
    have hl : ∀ p, y.SlotB w p → (loopEff out k d).get? p = d.get? p := fun p hp ↦ loopEff_same hok.loc k d fun h ↦ by
      obtain ⟨i, hi, -, -, h⟩ := out_lt hk h
      exact hWs p (hok.inW i hi p h) (SlotView.slotB_in hst hw hp)
    rw [runClaims]
    by_cases h : k.worker = w
    · subst h
      rw [List.filter_cons_of_pos (by simp), List.foldl_cons]
      refine runClaims_slot hw cs _ _ hcs' (fun p hp ↦ ?_) q hq
      unfold slotJobEff
      rw [SlotView.get?_slotEff hk8, SlotView.get?_slotEff hk8, SlotView.slotBytes_congr val k fun p hp ↦ (hl p hp).trans (he p hp), hl p hp, he p hp]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      refine runClaims_slot hw cs _ _ hcs' (fun p hp ↦ ?_) q hq
      unfold slotJobEff
      rw [SlotView.slotEff_same hk8 _ _ _ fun h' ↦ SlotView.slotB_apart hst hnw hk.2.2 hw h h' hp, hl p hp, he p hp]

end

/-! ## The dispatch -/

section
variable [Host] {P : DataMem → Prop} {inputs : BitVec 64 → Prop} {e : DataMem}

/-- **The claims share nothing but their worker's slot.** -/
theorem SlotView.Good.use (h : y.Good P inputs W e) (hok : OutsOk y tasks W val out outs Q) (hsp : OutsSplit tasks outs) :
    SlotUse y.T tasks (y.Bytes inputs W) (y.keep val e) (fun _ ↦ y.Rd inputs) (slotOutW y outs) (OutsDone out outs e) e := by
  obtain ⟨⟨-, -, hnw, hst, -⟩, -, -, hR, hWs⟩ := h
  have hW : ∀ {c q}, ClaimOf y.T tasks c → slotOutW y outs c q → y.Slots q ∨ W q := fun hc h ↦ h.imp (SlotView.slotB_in hst hc.2.2) fun h ↦ by
    obtain ⟨i, hi, -, -, h⟩ := out_lt hc h
    exact hok.inW i hi _ h
  exact {
    apart := fun c c' hc hc' hcc q hq h ↦ h.elim (slotOutW_apart hst hnw hok hWs hsp hc hc' hcc hq) fun h ↦
      absurd (hW hc hq) (not_or.mpr (hR q h))
    mine := fun c w q hc hw h h' ↦ h.elim (fun h ↦ Classical.byContradiction fun hne ↦ SlotView.slotB_apart hst hnw hc.2.2 hw hne h h') fun h ↦ by
      obtain ⟨i, hi, -, -, h⟩ := out_lt hc h
      exact absurd (SlotView.slotB_in hst hw h') (hWs q (hok.inW i hi q h))
    sub := fun _ _ _ h ↦ .inl h
    slot := fun w q hw h ↦ .inl (SlotView.slotB_in hst hw h)
    frame := fun c bs d d' hc h hd ↦ ⟨h.1, fun q hq ↦ (hd q (.inl ⟨.inr (.inr hq), fun hs ↦ by
      obtain ⟨i, hi, -, -, hi'⟩ := out_lt hc hq
      exact hWs q (hok.inW i hi q hi') (SlotView.slotB_in hst hc.2.2 hs)⟩)).trans (h.2 q hq)⟩
    blocks := fun _ _ _ _ ↦ rfl
    keep := fun w ks d d' h hd q hq ↦ (hd q (.inl hq)).trans (h q hq)
    init := fun _ _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩ }

/-- **What the slots and the outputs leave, in `DrainPost`'s clauses.** -/
theorem slotEnd {D : Disp} {γ : Ghost} {M : DataMem} (hT : D.T = y.T) (hn : D.job.tasks = tasks) (hinv : y.Good P inputs W D.m.dmem)
    (hok : OutsOk y tasks W val out outs Q) (hsp : OutsSplit tasks outs)
    (h : SlotReal D False False (y.keep val D.m.dmem) (slotOutW y outs) (OutsDone out outs D.m.dmem) γ M)
    (hwp : WordAt D.m.dmem (reg D.m .rdi + BitVec.ofNat 64 poolWorkers) 8 D.wp.toNat) (hdf : D.m.df = false) :
    ∃ lines', DrainEnd D.S D.T D.job D.first (slotJobEff y val out) (LateFree D.σ D.wp D.T D.tbs) D.rt D.σ D.tbs D.off D.lines D.m { D.m with dmem := M }
      γ.rt lines' := by
  obtain ⟨⟨-, -, hnw, hst, -⟩, -, -, -, hWs⟩ := hinv
  obtain ⟨cs, gs, h0, hsl, ⟨cs', gs', lines', h1, h2, -, hU, h3, h4, h5, h6, -, h7⟩, -, hid⟩ := h
  obtain rfl := h1.eq_of_subset h0 fun c hc ↦ (h2 c hc).1.2.1
  have hgs : cs'.flatMap gs' = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc ↦ (h2 c hc).1.1.1
  rw [hgs] at h4
  have hcs : ∀ c ∈ cs', ClaimOf y.T tasks c := by rw [← hT, ← hn]; exact h1.claimOf
  refine ⟨lines', ⟨cs', h1, fun q hq ↦ ?_⟩, h3, fun _ h ↦ (nomatch h), h4, h5, ⟨fun _ _ ↦ rfl, h6⟩, hdf, DrainEnd.ids_of hwp hid⟩
  simp only [not_or, not_and, Classical.not_not] at hq
  obtain ⟨n1, ⟨n2, n3⟩, nl, n4⟩ := hq
  have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := by
    intro h
    obtain ⟨b, hb, hb', hn, -⟩ := n4 h
    rcases h4 b hb hb' with h | ⟨i, hi, e⟩
    · cases h
    · exact hn i hi e
  by_cases hs : ∃ w < y.T, y.SlotB w q
  · obtain ⟨w, hw, hs⟩ := hs
    rw [runClaims_slot hst hnw hok hWs hw cs' _ D.m.dmem hcs (fun _ _ ↦ rfl) q hs]
    exact (hsl w (hT ▸ hw)).1 q hs
  by_cases ho : ∃ c ∈ cs', ∃ i, c.start ≤ i ∧ i < c.stop ∧ InRegions (outs i) q
  · obtain ⟨c, hc, ho⟩ := ho
    rw [runClaims_outs hst hnw hok hWs hsp D.m.dmem cs' _ hcs h1.pairwise c hc q ho]
    exact (h2 c hc).1.1.2 q ho
  have hw : ∀ c ∈ cs', ¬ slotOutW y outs c q := fun c hc h ↦ h.elim (fun h ↦ hs ⟨_, (hcs c hc).2.2, h⟩) fun h ↦ ho ⟨c, hc, h⟩
  have hoff : (runClaims (slotJobEff y val out) cs' D.m.dmem).get? q = D.m.dmem.get? q := by
    cases cs' with
    | nil => rfl
    | cons k ks => exact runClaims_off (W := slotOutW y outs) (fun c d q h ↦ slotJobEff_same (k_lt hst hnw (hcs k List.mem_cons_self).2.2) hok.loc c d h) _ _ hw
  rw [hoff]
  by_cases hc : ∃ w < D.T, InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  · obtain ⟨w, hwT, hc⟩ := hc
    exact (hU id).2 w hwT q hc
  refine h7 q ?_
  rintro ((h | h | h | h) | h | h | ⟨c, hc', h⟩)
  · exact n1 h
  · exact n2 h
  · exact n3 h
  · exact nl h
  · exact hrt h
  · exact hc h
  · exact hw c hc' h

end

variable [Host] {rt : Runtime} {S off : Nat} {tbs : Nat → BitVec 64} {cell wp vt : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {outI : Int64} {J₀ I stop : MachineState → Prop}
  {i : Fin 6} {P : DataMem → Prop} {inputs : BitVec 64 → Prop}

/-- **A dispatch of a `drain_into_slots` job**: from the pool's contract, the site (`DispatchAt`), the claims' confined walks, the job's memory at the call, and the
place of the job's bytes, to the end of the site's wait, with the result of `ClaimRunIn.dispatch`. -/
theorem SlotRunIn.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S y.T tbs off ⟨y.data, vt, tasks, Kraken.label! (trampoline i)⟩ cell σ lines wp o m slot priv outI J₀ I stop)
    (hrun : SlotRunIn rt S cell i y vt tasks P inputs val out outs W) (hok : OutsOk y tasks W val out outs Q) (hsp : OutsSplit tasks outs)
    (hgood : y.Good P inputs W m.dmem)
    (hJ : ∀ stk mem, JobPlace (dispOf rt S y.T tbs off ⟨y.data, vt, tasks, Kraken.label! (trampoline i)⟩ cell σ lines 0 m slot priv stop stk mem)
      (y.Bytes inputs W) fun q ↦ y.Slots q ∨ W q)
    (hhu : HoleUnmapped m.dmem) (hnw : ∀ w < y.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = outI ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S y.T ⟨y.data, vt, tasks, Kraken.label! (trampoline i)⟩ 0 (slotJobEff y val out) (LateFree σ wp y.T tbs) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken y.T wp σ.thr m.dmem st.data.dmem) o := by
  have ew := there_wp hA.there
  subst ew
  have hst := hgood.1.2.2.2.1
  refine (ClaimRunSlots.dispatch hd hA (fun _ ↦ hA.stops) (fun short ↦ hrun short tbs stop m.dmem hgood ((hJ (fun _ ↦ 0) m.dmem).gotOff hA.rtAt.2.2)) (hgood.use hok hsp) (fun stk mem ↦ (hJ stk mem).ok (fun _ q h ↦ .inl (.inr (.inl h)))
    fun c q hc h ↦ h.imp (SlotView.slotB_in hst hc.2.2) fun h ↦ ?_) hhu fun _ ↦ hnw).mono fun st h ↦ h.imp DrainStop.plain fun ⟨h1, h2, h3, γ, h4⟩ ↦ ⟨h1, h2, h3, ?_, ?_⟩
  · obtain ⟨i, hi, -, -, h⟩ := out_lt hc h
    exact hok.inW i hi _ h
  · exact ⟨γ.rt, slotEnd (D := dispOf rt S y.T tbs off ⟨y.data, vt, tasks, Kraken.label! (trampoline i)⟩ cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem)
      rfl rfl hgood hok hsp h4 hA.there.array.1 hA.pre.2.2.2.2.2.2.2.2⟩
  · obtain ⟨-, -, -, -, -, h, -⟩ := h4
    exact h

#guard_axioms SlotRunIn.dispatch

end

end ProverAsm.Bus.X64.Products
