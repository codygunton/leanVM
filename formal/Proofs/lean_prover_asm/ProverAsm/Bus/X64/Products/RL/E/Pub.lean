module

public import ProverAsm.Bus.X64.Products.RL.E.Serial
public import ProverAsm.Bus.X64.Products.Slots.Admissible

/-!
# `gkr::prove_products_with`: `RL`'s part e, `vertical::fold`'s job when it is published (8040)

`drain` (8055) takes the published job's contract (`JobSpec`, from `VFoldJobSpec`) and the
admissibility of its claims (`DrainSpecRaceFree`'s other hypotheses). A claim of the job writes its
worker's slot and its tasks' output groups; a task past the job's writes nothing (`vOutG`), which
the contract cannot tell from `vertical::fold`'s own write (`jobSpec_congr`).

- `vfoldGroups_task`: a task folds groups of its tree from its first, a multiple of `TASK = 32`,
  fewer than 32 on;
- `vfold_outLocal`: each task writes its groups' bytes, the same whatever memory (`OutLocal`);
- `vfold_outsApart`: two tasks' groups are apart, and apart from the slots (`OutsApart`): the tasks
  are distinct (`vfoldTasks_nodup`), two groups of one tree apart, the trees' outputs apart;
- `vfold_admissible`: `DrainSpecRaceFree`'s hypotheses but the trampoline's contract, by the slot
  jobs' (`slot_confined`, `slot_raceFree`, `slot_commute`, `slot_invFrame`);
- `vfold_jobSpecG`: the job's contract (`VFoldJobSpec`) on that effect;
- `vfold_drain`: `drain` on the published job (`vJob`) runs its claims in index order outside
  `DrainFrame`; `vfold_runClaims_same`: they write only the slots and the trees' output groups.
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Contract.Bus.Callees (LaneReps)

@[expose] public section

/-! ### Writes of 1536 bytes -/

section
variable {α : Type} (a : α → BitVec 64) (bs : α → List UInt8) (hb : ∀ x, (bs x).length = 1536)
include hb

/-- Writes of 1536 bytes each keep a byte none of them holds. -/
theorem foldl_put_out (p : BitVec 64) : ∀ (l : List α) (d : DataMem), (∀ x ∈ l, ¬InRange (a x) 1536 p) →
    (l.foldl (fun d x ↦ putBytes d (a x) (bs x)) d).get? p = d.get? p
  | [], _, _ => rfl
  | x :: l, d, h => by
    rw [List.foldl_cons, foldl_put_out p l _ fun y hy => h y (List.mem_cons_of_mem _ hy),
      ChunksView.get?_putBytes _ _ _ _ (by rw [hb]; decide), hb,
      ite_eq_right (show ¬(p - a x).toNat < 1536 from h x (List.mem_cons_self ..))]

/-- Writes of 1536 bytes each put in a byte one of them holds what does not depend on memory. -/
theorem foldl_put_fixed (p : BitVec 64) : ∀ (l : List α) (d d' : DataMem), (∃ x ∈ l, InRange (a x) 1536 p) →
    (l.foldl (fun d x ↦ putBytes d (a x) (bs x)) d).get? p =
      (l.foldl (fun d x ↦ putBytes d (a x) (bs x)) d').get? p
  | [], _, _, h => by obtain ⟨_, hx, _⟩ := h; cases hx
  | x :: l, d, d', h => by
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hl : ∃ y ∈ l, InRange (a y) 1536 p
    · exact foldl_put_fixed p l _ _ hl
    have hl' : ∀ y ∈ l, ¬InRange (a y) 1536 p := fun y hy h' => hl ⟨y, hy, h'⟩
    rw [foldl_put_out a bs hb p l _ hl', foldl_put_out a bs hb p l _ hl',
      ChunksView.get?_putBytes _ _ _ _ (by rw [hb]; decide),
      ChunksView.get?_putBytes _ _ _ _ (by rw [hb]; decide)]
    obtain ⟨y, hy, hin⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [ite_eq_left (show (p - a y).toNat < (bs y).length by rw [hb]; exact hin),
        ite_eq_left (show (p - a y).toNat < (bs y).length by rw [hb]; exact hin)]
    · exact absurd hin (hl' y hy)

omit hb in
/-- Writes keep mapped memory mapped. -/
theorem foldl_put_kept : ∀ (l : List α) (d : DataMem), Kept d (l.foldl (fun d x ↦ putBytes d (a x) (bs x)) d)
  | [], _ => fun _ h => h
  | x :: l, d => fun q hq => foldl_put_kept l _ q (ChunksView.kept_putBytes d (a x) (bs x) q hq)

end

/-- A fold that agrees on the list's elements. -/
theorem vfold_foldl_congr {α β : Type} {f g : β → α → β} : ∀ (l : List α), (∀ x ∈ l, ∀ b, f b x = g b x) →
    ∀ b, l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | x :: l, h, b => by
    rw [List.foldl_cons, List.foldl_cons, h x (List.mem_cons_self ..) b]
    exact vfold_foldl_congr l (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

/-! ### The job's outputs -/

/-- Task `i`'s write of its output groups (`VFoldJobSpec`'s). -/
def vOut {Rp : LaneReps} (enc : GroupEnc Rp) (inputs : Fin 3 → Vertical.Input) (r : E)
    (dst : Fin 3 → BitVec 64) (i : Nat) (d : DataMem) : DataMem :=
  (vfoldGroups inputs i).foldl (fun d j ↦ putBytes d (vfoldOut dst j).1
    (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) d

/-- Task `i`'s write, nothing past the `n` tasks. -/
def vOutG {Rp : LaneReps} (enc : GroupEnc Rp) (inputs : Fin 3 → Vertical.Input) (r : E)
    (dst : Fin 3 → BitVec 64) (n i : Nat) (d : DataMem) : DataMem :=
  if i < n then vOut enc inputs r dst i d else d

/-- The bytes task `i` writes: its output groups, none past the `n` tasks. -/
def vOutW (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (n i : Nat) (p : BitVec 64) : Prop :=
  i < n ∧ ∃ j ∈ vfoldGroups inputs i, InRange (vfoldOut dst j).1 1536 p

/-- **Each task writes its groups**, the same bytes whatever memory, mapped memory kept. -/
theorem vfold_outLocal {Rp : LaneReps} (enc : GroupEnc Rp) (inputs : Fin 3 → Vertical.Input) (r : E)
    (dst : Fin 3 → BitVec 64) (n : Nat) : OutLocal (vOutG enc inputs r dst n) (vOutW inputs dst n) := by
  have hb : ∀ j : Fin 3 × Nat, (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2)).length = 1536 :=
    fun _ => enc.length _
  refine ⟨fun i d p h => ?_, fun i d d' p h => ?_, fun i d => ?_⟩
  · unfold vOutG
    split
    · unfold vOut
      exact foldl_put_out (fun j => (vfoldOut dst j).1) _ hb p _ d fun j hj hin => h ⟨‹i < n›, j, hj, hin⟩
    · rfl
  · obtain ⟨hi, hex⟩ := h
    simp only [vOutG, ite_eq_left hi, vOut]
    exact foldl_put_fixed (fun j => (vfoldOut dst j).1) _ hb p _ d d' hex
  · unfold vOutG vOut
    split
    · exact foldl_put_kept (fun j => (vfoldOut dst j).1) _ _ d
    · exact fun _ h => h

/-- **A task folds groups of its tree** from its first, a multiple of `32`, fewer than `32` on. -/
theorem vfoldGroups_task {inputs : Fin 3 → Vertical.Input} {i : Nat}
    (hi : i < (vfoldTasks (vNOut inputs)).length) {j : Fin 3 × Nat} (h : j ∈ vfoldGroups inputs i) :
    ∃ f, (vfoldTasks (vNOut inputs))[i]? = some (j.1.val, f) ∧ f ≤ j.2 ∧ j.2 < f + 32 ∧ f % 32 = 0 := by
  have e : (vfoldTasks (vNOut inputs)).getD i (0, 0) = (vfoldTasks (vNOut inputs))[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  unfold vfoldGroups at h
  dsimp only at h
  rw [e] at h
  split at h
  · rename_i ht
    simp only [List.mem_map, List.mem_filter, List.mem_range'_1] at h
    obtain ⟨g, ⟨⟨hg0, hg⟩, -⟩, rfl⟩ := h
    have hmem : ((vfoldTasks (vNOut inputs))[i].1, (vfoldTasks (vNOut inputs))[i].2) ∈ vfoldTasks (vNOut inputs) :=
      List.getElem_mem hi
    obtain ⟨-, k, -, hk⟩ := vfoldTasks_mem.mp hmem
    refine ⟨(vfoldTasks (vNOut inputs))[i].2, by rw [List.getElem?_eq_getElem hi], hg0, ?_, by omega⟩
    have : g < (vfoldTasks (vNOut inputs))[i].2 + Vertical.TASK := by omega
    exact this
  · simp at h

/-- A group of tree `t` that task `i` folds is in tree `t`'s outputs. -/
theorem vfoldOut_in {inputs : Fin 3 → Vertical.Input} {dst : Fin 3 → BitVec 64}
    (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t)) {i : Nat} {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) {p : BitVec 64} (h : InRange (vfoldOut dst j).1 1536 p) :
    InRange (dst j.1) (1536 * Vertical.nOutOf inputs j.1) p :=
  inRange_off_le (hnwd j.1) (by have := vfoldGroups_lt hj; omega) h

/-- A group's 1536 bytes do not wrap around. -/
theorem vfoldOut_noWrap {inputs : Fin 3 → Vertical.Input} {dst : Fin 3 → BitVec 64}
    (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t)) {i : Nat} {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) : NoWrap (vfoldOut dst j).1 1536 := by
  have hl := vfoldGroups_lt hj
  have hn := hnwd j.1
  unfold NoWrap at hn ⊢
  unfold vfoldOut
  dsimp only
  rw [off_toNat_lt (by omega)]
  omega

/-- **Two tasks' groups are apart, and apart from the slots**: two distinct tasks own distinct
groups, two groups of one tree are apart, the trees' outputs are apart (`htr`) and apart from the
slots (`hWs`). -/
theorem vfold_outsApart {inputs : Fin 3 → Vertical.Input} {dst : Fin 3 → BitVec 64} {y : SlotView}
    (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    (htr : ∀ t t' : Fin 3, t ≠ t' →
      Apart (dst t) (1536 * Vertical.nOutOf inputs t) (dst t') (1536 * Vertical.nOutOf inputs t'))
    (hWs : ∀ p, vfoldW inputs dst p → ¬y.Slots p) :
    OutsApart y (vOutW inputs dst (vfoldTasks (vNOut inputs)).length) := by
  refine ⟨fun i p ⟨_, j, hj, hp⟩ => hWs p ⟨j.1, vfoldOut_in hnwd hj hp⟩, fun i i' p hne h h' => ?_⟩
  obtain ⟨hi, j, hj, hp⟩ := h
  obtain ⟨hi', j', hj', hp'⟩ := h'
  by_cases e : j = j'
  · subst e
    obtain ⟨f, hf, hf1, hf2, hf3⟩ := vfoldGroups_task hi hj
    obtain ⟨f', hf', hf1', hf2', hf3'⟩ := vfoldGroups_task hi' hj'
    have hff : f = f' := by omega
    subst hff
    obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.mp hf
    exact hne ((vfoldTasks_nodup _).eq_of_getElem?_eq hl (hf.trans hf'.symm))
  by_cases et : j.1 = j'.1
  · have hn : j.2 ≠ j'.2 := fun h2 => e (Prod.ext et h2)
    have hl := vfoldGroups_lt hj
    have hl' := vfoldGroups_lt hj'
    rcases Nat.lt_or_gt_of_ne hn with h2 | h2
    · exact not_both (vfoldOut_noWrap hnwd hj) (vfoldOut_noWrap hnwd hj')
        (vfoldOut_apart (hnwd j.1) ⟨et, h2⟩ (by rw [← et] at hl'; exact hl')) hp hp'
    · exact not_both (vfoldOut_noWrap hnwd hj') (vfoldOut_noWrap hnwd hj)
        (vfoldOut_apart (hnwd j'.1) ⟨et.symm, h2⟩ (by rw [et] at hl; exact hl)) hp' hp
  · exact not_both (hnwd j.1) (hnwd j'.1) (htr j.1 j'.1 et) (vfoldOut_in hnwd hj hp) (vfoldOut_in hnwd hj' hp')

/-! ### Admissibility and the contract -/

/-- The job's values: each task's three messages. -/
abbrev vVal (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (i : Nat) : List E :=
  (List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t)

/-- The job's invariant (`SlotJobSpec`'s, `SlotInv`). -/
abbrev vInv [Kraken.Labels] (Rp : LaneReps) (y : SlotView) (inputs : Fin 3 → Vertical.Input) (r : E)
    (eq : SplitEq) (dst : Fin 3 → BitVec 64) (inp : BitVec 64 → Prop) (d : DataMem) : Prop :=
  SlotInv y (fun d ↦ VFoldEnvAt Rp inp d y.env inputs r eq dst) inp (vfoldW inputs dst) d

/-- **`vertical::fold`'s job meets `DrainSpecRaceFree`'s hypotheses** but the trampoline's contract,
its effect on the claims of a dispatch (`slotGEff`, the outputs `vOutG`): no claim allocates
(`Same` is equality), none needs readiness, none keeps a heap block, none has thread-local memory;
the claims are confined to their slots and groups, race-free and commute; the invariant reads no
byte a claim writes. The slots (384 bytes each, 12 values) do not reach the top of memory; the
trees' outputs do not wrap around and are apart from each other and from the slots; the `WORKER_ID`
cell is none of them; the view's words and the `tls_index` are no output. -/
theorem vfold_admissible [Kraken.Labels] {Rp : LaneReps} (enc : GroupEnc Rp) {y : SlotView}
    (hy : y.stride = 384) (hk : y.k = 12) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64)
    {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {dst : Fin 3 → BitVec 64}
    (inp : BitVec 64 → Prop) {cell : BitVec 64}
    (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    (htr : ∀ t t' : Fin 3, t ≠ t' →
      Apart (dst t) (1536 * Vertical.nOutOf inputs t) (dst t') (1536 * Vertical.nOutOf inputs t'))
    (hWs : ∀ p, vfoldW inputs dst p → ¬y.Slots p)
    (hcell : ∀ i < 8, ¬y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬vfoldW inputs dst (cell + BitVec.ofNat 64 i))
    (hwW : ∀ w ∈ y.words, ∀ i < 8, ¬vfoldW inputs dst (w.1 + BitVec.ofNat 64 i))
    (htW : ∀ i < 16, ¬vfoldW inputs dst (addrOf tlsIndex + BitVec.ofNat 64 i)) :
    UpToBlocks (slotGEff y (vfoldTasks (vNOut inputs)).length (vVal inputs r eq)
        (vOutG enc inputs r dst (vfoldTasks (vNOut inputs)).length)) Eq (fun _ _ ↦ False) (fun _ ↦ False) ∧
      HeapReads (SlotJ y cell inp (vfoldW inputs dst)) (fun _ ↦ []) ∧
      Confined (slotGEff y (vfoldTasks (vNOut inputs)).length (vVal inputs r eq)
          (vOutG enc inputs r dst (vfoldTasks (vNOut inputs)).length))
        (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length))
        (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length)) cell ∧
      InvFrame (vInv Rp y inputs r eq dst inp)
        (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length)) ∧
      ReadyFrame (fun _ _ ↦ True)
        (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length)) ∧
      InvSame Eq (vInv Rp y inputs r eq dst inp) ∧ ReadySame Eq (fun _ _ ↦ True) ∧
      FreeFrame (slotGEff y (vfoldTasks (vNOut inputs)).length (vVal inputs r eq)
          (vOutG enc inputs r dst (vfoldTasks (vNOut inputs)).length))
        (vInv Rp y inputs r eq dst inp) (fun _ _ ↦ True) (fun _ ↦ False) ∧
      RaceFree (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length))
        (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length))
        (fun _ ↦ False) ∧
      AtomicWords (fun _ ↦ False) ∧
      CommuteUpTo Eq (slotGEff y (vfoldTasks (vNOut inputs)).length (vVal inputs r eq)
        (vOutG enc inputs r dst (vfoldTasks (vNOut inputs)).length)) := by
  have hst : 8 + 24 * y.k ≤ y.stride := by rw [hy, hk]; decide
  have hout := vfold_outLocal enc inputs r dst (vfoldTasks (vNOut inputs)).length
  have ha := vfold_outsApart (y := y) hnwd htr hWs
  have hc : ∀ i < 8, ¬y.Slots (cell + BitVec.ofNat 64 i) ∧
      ∀ j < (vfoldTasks (vNOut inputs)).length,
        ¬vOutW inputs dst (vfoldTasks (vNOut inputs)).length j (cell + BitVec.ofNat 64 i) :=
    fun i hi => ⟨(hcell i hi).1, fun _ _ ⟨_, g, hg, hp⟩ => (hcell i hi).2 ⟨g.1, vfoldOut_in hnwd hg hp⟩⟩
  have hW : ∀ i < (vfoldTasks (vNOut inputs)).length, ∀ p,
      vOutW inputs dst (vfoldTasks (vNOut inputs)).length i p → vfoldW inputs dst p :=
    fun _ _ p ⟨_, g, hg, hp⟩ => ⟨g.1, vfoldOut_in hnwd hg hp⟩
  exact ⟨upToBlocks_eq _, fun _ _ _ => rfl, slot_confined hst hnw hout ha hc,
    slot_invFrame (P := fun d ↦ VFoldEnvAt Rp inp d y.env inputs r eq dst) (inputs := inp) hW hwW htW,
    readyFrame_true _, invSame_eq _, readySame_eq _, freeFrame_none _ _ _, slot_raceFree hst hnw ha,
    fun _ h => h.elim, fun c c' h d => slot_commute hst hnw hout ha hc c c' h d⟩

/-- **`vertical::fold`'s job's contract on the claims of a dispatch** (`VFoldJobSpec`'s, its effect
`slotGEff` with the outputs `vOutG`: the same on every claim a dispatch makes, `jobSpec_congr`). -/
theorem vfold_jobSpecG [Host] {Rp : LaneReps} {enc : GroupEnc Rp} {rt : Runtime} {S dtp : Nat} {cell : BitVec 64}
    (hj : VFoldJobSpec Rp enc rt S dtp cell) {y : SlotView} (vt : BitVec 64) (hy : y.stride = 384) (hk : y.k = 12)
    {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {dst : Fin 3 → BitVec 64} (inp : BitVec 64 → Prop)
    (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t)) (hal : ∀ t, (dst t).toNat % 32 = 0)
    (hfit : ∀ t, EqFits eq (Vertical.nOutOf inputs t)) (hok : ∀ t, VInputOk (inputs t)) (tbs : Nat → BitVec 64) :
    JobSpec rt S y.T tbs dtp ⟨y.data, vt, (vfoldTasks (vNOut inputs)).length, Kraken.label! (trampoline 0)⟩ cell
      (vInv Rp y inputs r eq dst inp) (SlotJ y cell inp (vfoldW inputs dst)) (fun _ _ ↦ True)
      (slotGEff y (vfoldTasks (vNOut inputs)).length (vVal inputs r eq)
        (vOutG enc inputs r dst (vfoldTasks (vNOut inputs)).length)) Eq (fun _ ↦ []) :=
  jobSpec_congr (hj y vt inputs r eq dst inp hy hk hnwd hal hfit hok tbs) fun c hc => funext fun d => by
    rw [slotGEff_of hc]
    show y.slotEff _ c (loopEff _ c d) = y.slotEff _ c (loopEff _ c d)
    unfold loopEff
    congr 1
    refine vfold_foldl_congr _ (fun i hi b => ?_) d
    have h1 := hc.1
    have h2 : c.stop ≤ (vfoldTasks (vNOut inputs)).length := hc.2.1
    rw [List.mem_range'_1] at hi
    exact (ite_eq_left (show i < (vfoldTasks (vNOut inputs)).length by omega)).symm

/-! ### `drain` on the published job -/

/-- The job `vertical::fold`'s dispatch publishes (8040 to 8043): the view's data, the vtable `vt`,
the tasks, the trampoline `0`. -/
abbrev vJob [Kraken.Labels] (y : SlotView) (vt : BitVec 64) (inputs : Fin 3 → Vertical.Input) : Job :=
  ⟨y.data, vt, (vfoldTasks (vNOut inputs)).length, Kraken.label! (trampoline 0)⟩

/-- The job's claims' effect on a dispatch (`slotGEff`, the outputs `vOutG`). -/
abbrev vEff [Kraken.Labels] {Rp : LaneReps} (enc : GroupEnc Rp) (y : SlotView) (inputs : Fin 3 → Vertical.Input)
    (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) : Claim → DataMem → DataMem :=
  slotGEff y (vfoldTasks (vNOut inputs)).length (vVal inputs r eq)
    (vOutG enc inputs r dst (vfoldTasks (vNOut inputs)).length)

/-- **`drain` on `vertical::fold`'s published job** (8055): under the pool's contract for race-free
jobs (`DrainSpecRaceFree`), the job's contract (`VFoldJobSpec`) and its admissibility
(`vfold_admissible`), `drain`, entered with the job published, the counter at `0`, the job's
invariant, the runtime's state and the workers' scratches in place, the job's bytes and its stack off
the runtime's state and its stack apart from the job's bytes, runs the claims of a tiling in index
order (`DrainPost.inOrder`): memory is their run outside `DrainFrame`; the runtime goes to some `σ'`
and `lines'` (`RtStep`). -/
theorem vfold_drain [Host] {Rp : LaneReps} {enc : GroupEnc Rp} {rt : Runtime} {S dtp : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell dtp) (hj : VFoldJobSpec Rp enc rt S dtp cell) {y : SlotView}
    (vt : BitVec 64) (hy : y.stride = 384) (hk : y.k = 12) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64)
    {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {dst : Fin 3 → BitVec 64} (inp : BitVec 64 → Prop)
    (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    (htr : ∀ t t' : Fin 3, t ≠ t' →
      Apart (dst t) (1536 * Vertical.nOutOf inputs t) (dst t') (1536 * Vertical.nOutOf inputs t'))
    (hWs : ∀ p, vfoldW inputs dst p → ¬y.Slots p)
    (hcell : ∀ i < 8, ¬y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬vfoldW inputs dst (cell + BitVec.ofNat 64 i))
    (hwW : ∀ w ∈ y.words, ∀ i < 8, ¬vfoldW inputs dst (w.1 + BitVec.ofNat 64 i))
    (htW : ∀ i < 16, ¬vfoldW inputs dst (addrOf tlsIndex + BitVec.ofNat 64 i))
    (hal : ∀ t, (dst t).toNat % 32 = 0) (hfit : ∀ t, EqFits eq (Vertical.nOutOf inputs t))
    (hok : ∀ t, VInputOk (inputs t)) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {w0 : Nat} :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S y.T (vJob y vt inputs) cell 0 w0 m ∧ vInv Rp y inputs r eq dst inp m.dmem ∧
        ProverAsm.Runtime.RtAt rt σ m.dmem ∧ TlsScratch σ y.T tbs dtp lines m.dmem ∧
        (∀ p, SlotJ y cell inp (vfoldW inputs dst) p ∨ scratchRet m (S + drainFrame) p →
          OffRt σ y.T tbs dtp lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬SlotJ y cell inp (vfoldW inputs dst) p)
      (fun m m' ↦ (∃ cs, Tiles y.T 0 (vfoldTasks (vNOut inputs)).length cs ∧
          SameOutside (runClaims (vEff enc y inputs r eq dst) cs m.dmem) m'.dmem (DrainFrame S σ y.T lines m)) ∧
        (Saved m m' ∧ m'.df = false) ∧ ∃ σ' lines', RtStep rt y.T tbs dtp σ lines σ' lines' m m') := by
  have hJ := vfold_jobSpecG hj vt hy hk (r := r) inp hnwd hal hfit hok tbs
  obtain ⟨hu, hh, hc, hinv, hrf, his, hrs, hff, hrace, hat, hcomm⟩ :=
    vfold_admissible enc hy hk hnw (r := r) (eq := eq) inp (cell := cell) hnwd htr hWs hcell hwW htW
  intro m hP
  refine (hd y.T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ hu hJ hh hc hinv hrf his hrs hff hrace hat hcomm m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨_, _, _, σ', lines', -, -, -, -, hstep, -⟩ := hpost.1
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder hu hcomm
  exact ⟨⟨cs, ht, fun p hp ↦ hso p fun h ↦ hp (h.imp_right (·.imp_right (·.resolve_left id)))⟩, hsv,
    σ', lines', hstep⟩

/-- **The job's claims run in sequence write only the slots and the trees' output groups**
(`Confined`'s first clause, `slotGW_cases`). -/
theorem vfold_runClaims_same [Kraken.Labels] {Rp : LaneReps} (enc : GroupEnc Rp) {y : SlotView}
    (hy : y.stride = 384) (hk : y.k = 12) {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
    {dst : Fin 3 → BitVec 64} (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    (hcf : ∀ c d, SameOutside d (vEff enc y inputs r eq dst c d)
      (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length) c)) :
    ∀ (cs : List Claim) (d : DataMem),
      SameOutside d (runClaims (vEff enc y inputs r eq dst) cs d) (fun p ↦ y.Slots p ∨ vfoldW inputs dst p)
  | [], _ => fun _ _ ↦ rfl
  | c :: cs, d => fun p hp ↦ by
    have hst : 8 + 24 * y.k ≤ y.stride := by rw [hy, hk]; decide
    refine (vfold_runClaims_same enc hy hk hnwd hcf cs _ p hp).trans (hcf c d p fun h ↦ hp ?_)
    rcases slotGW_cases hst h with h | ⟨i, -, -, j, hj, hin⟩
    · exact .inl h
    · exact .inr ⟨j.1, vfoldOut_in hnwd hj hin⟩

/-- **A byte `drain` keeps** (`vfold_drain`'s post): one of no slot, no tree's output group and off
`DrainFrame` (the scratch stack, the counter, the runtime's memory) holds after `drain` what it held
at its entry. The panic payload's word (`poolPanicPayload`) is one, so `resume_unwind`'s branch
(9327) reads its entry value. -/
theorem vfold_drain_get [Kraken.Labels] {Rp : LaneReps} (enc : GroupEnc Rp) {y : SlotView}
    (hy : y.stride = 384) (hk : y.k = 12) {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
    {dst : Fin 3 → BitVec 64} (hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    (hcf : ∀ c d, SameOutside d (vEff enc y inputs r eq dst c d)
      (slotGW y (vfoldTasks (vNOut inputs)).length (vOutW inputs dst (vfoldTasks (vNOut inputs)).length) c))
    {S : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {cs : List Claim} {m m' : MachineData}
    (hso : SameOutside (runClaims (vEff enc y inputs r eq dst) cs m.dmem) m'.dmem (DrainFrame S σ y.T lines m))
    {q : BitVec 64} (hq : ¬DrainFrame S σ y.T lines m q) (hq' : ¬(y.Slots q ∨ vfoldW inputs dst q)) :
    m'.dmem.get? q = m.dmem.get? q :=
  (hso q hq).trans (vfold_runClaims_same enc hy hk hnwd hcf cs m.dmem q hq')

end

end ProverAsm.Bus.X64.Products.RL.E
