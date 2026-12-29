module

public import ProverX64V3Clmul.Runtime.Ghost.Lift
public import ProverAsm.Runtime.ClaimOnce
import ProverAsm.Heavy

/-!
# A claim's ghost run beside a shared `Once` cell (x86-64)

The claim's ghost memory tells the claim's mode at the cell `O` (`OnceMode`): the word there is COMPLETE when the claim has seen the value published, and is not
before, whatever the machine's memory holds. In each mode the ghost run is a `ClaimStep` with the cell's bytes that the mode gives (`O.Rg`, `O.Wr`) and the others
held off (`O.Held`).

**One ghost runtime for all modes** (`ghostRt_mode`). The cell's bytes are never the ghost runtime's. A published value's blocks are live blocks of the ghost state
of each claim that has seen it, as the blocks `F` that all claims share from the start: the claim may only read them (`md.blocks F`). So no contract changes with the mode.

- `OSim md g st bs`: the ghost state `g` stands for the machine's state `st` in the mode `md`, the claim's blocks being `bs`.
- `once_run`: a ghost run in one mode is the claim's walk `OnceGo` in the machine, which goes on where the run ends.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- What a claim reads of its own, and of the blocks `F` that all claims share. -/
abbrev RdF (R : BitVec 64 → Prop) (F : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := R q ∨ InWords F q

/-- What a claim in the mode `md` reads of its own and of the cell, without the value's blocks. -/
def OnceCell.Rg (O : OnceCell) (md : OnceMode) (R : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  R q ∨ match md with
    | .closed => False
    | .run _ => O.V q
    | .seen _ => O.A q

/-- The blocks that a claim in the mode `md` may only read. -/
def OnceMode.blocks (F : List (BitVec 64 × Nat)) : OnceMode → List (BitVec 64 × Nat)
  | .seen hs => F ++ hs
  | _ => F

/-- The cell's bytes that a claim in the mode `md` may not use, and the job's bytes `O.Z`: a claim uses such a byte only if it is among its own. -/
def OnceCell.Held (O : OnceCell) : OnceMode → BitVec 64 → Prop
  | .closed => O.B
  | .run _ => fun q ↦ InRange O.a 4 q ∨ O.Z q
  | .seen _ => O.Z

/-- The cell's bytes that tell the mode `md`. -/
def OnceCell.ModeByte (O : OnceCell) : OnceMode → BitVec 64 → Prop
  | .seen hs => O.Val hs
  | _ => InRange O.a 4

/-- The ghost memory `d` tells the mode `md`. -/
def OnceCell.ModeAt (O : OnceCell) : OnceMode → DataMem → Prop
  | .seen hs => O.Built hs
  | _ => fun d ↦ ¬ WordAt d O.a 4 0

/-- **What a claim's run takes of the cell**: its bytes are off the claim's own and off the hole, the word is none of the value's, and the value's bytes tell the
value and its blocks, which are blocks as the allocator gives them. -/
structure OnceCell.Ok [Kraken.Labels] (O : OnceCell) (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) : Prop where
  off : ∀ q, AllocRd S R W m [] q → ¬ O.A q
  hole : ∀ q, O.A q → ¬ InHole q
  word : ∀ q, InRange O.a 4 q → ¬ O.V q
  read : ∀ d d', (∀ q, O.V q ∨ InWords (O.H d) q → d'.get? q = d.get? q) → O.H d' = O.H d ∧ (O.I d → O.I d')
  blocks : ∀ d, O.I d → (O.H d).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    ∀ b ∈ O.H d, NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 62 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64
  apart : ∀ d, O.I d → ∀ q, InWords (O.H d) q → ¬ O.A q

/-- **The ghost state `g` stands for the machine's state `st`** in the mode `md`: the claim holds the blocks `bs`. -/
structure OSim [Kraken.Labels] (O : OnceCell) (F : List (BitVec 64 × Nat)) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (md : OnceMode)
    (g st : MachineState) (bs : List (BitVec 64 × Nat)) : Prop where
  sim : Sim S tb (O.Rg md R) (O.Wr md W) (O.Held md) m g st (bs ++ md.blocks F)
  mode : O.ModeAt md g.data.dmem

end

public section

section
variable [Kraken.Labels] {O : OnceCell} {F : List (BitVec 64 × Nat)} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

omit [Kraken.Labels] in
theorem OnceCell.held_B {md : OnceMode} {q : BitVec 64} (h : O.Held md q) : O.B q := by
  cases md with
  | closed => exact h
  | run o => exact h.imp_left .inl
  | seen hs => exact .inr h

omit [Kraken.Labels] in
/-- What the claim reads in the machine: its own bytes and the cell's, and the blocks that it may only read. -/
theorem OnceCell.rd_eq (md : OnceMode) : O.Rd md (RdF R F) = fun q ↦ O.Rg md R q ∨ InWords (md.blocks F) q := by
  funext q
  cases md with
  | closed => simp only [OnceCell.Rd, OnceCell.Rg, OnceMode.blocks, or_false]
  | run o => simp only [OnceCell.Rd, OnceCell.Rg, OnceMode.blocks, or_right_comm]
  | seen hs => simp only [OnceCell.Rd, OnceCell.Rg, OnceMode.blocks, inWords_append, OnceCell.A, eq_iff_iff]; tauto

/-- **A claim's base is the same in each mode.** -/
theorem OnceCell.base_mode {md : OnceMode} {q : BitVec 64} : GBase S (O.Rg md R) (O.Wr md W) (O.Held md) m q ↔ GBase S R W O.B m q := by
  cases md <;> simp only [GBase, AllocRd, OnceCell.Rg, OnceCell.Wr, OnceCell.Held, OnceCell.B, OnceCell.A, OnceMode.open?, Option.isSome] <;> tauto

theorem GInv.congr {R' W' X X' : BitVec 64 → Prop} (hb : ∀ q, GBase S R W X m q ↔ GBase S R' W' X' m q) {σ : RtState} {d : DataMem}
    (h : GInv S tb R W X m σ d) : GInv S tb R' W' X' m σ d :=
  ⟨fun q ↦ by rw [h.own q, hb q], h.hole, fun q hq ↦ h.base q ((hb q).mpr hq), h.marks, h.full, h.tls, h.thr, h.small⟩

theorem OnceCell.ginv_mode {md : OnceMode} {σ : RtState} {d : DataMem} :
    GInv S tb (O.Rg md R) (O.Wr md W) (O.Held md) m σ d ↔ GInv S tb R W O.B m σ d :=
  ⟨GInv.congr fun _ ↦ OnceCell.base_mode, GInv.congr fun _ ↦ OnceCell.base_mode.symm⟩

/-- **The ghost runtime is the same in each mode.** -/
theorem OnceCell.ghostRt_mode {rt : Runtime} {md : OnceMode} : ghostRt rt S tb (O.Rg md R) (O.Wr md W) (O.Held md) m = ghostRt rt S tb R W O.B m := by
  have h : GInv S tb (O.Rg md R) (O.Wr md W) (O.Held md) m = GInv S tb R W O.B m := funext fun σ ↦ funext fun d ↦ propext OnceCell.ginv_mode
  simp only [ghostRt, h]

/-- The mode is told by bytes that the claim does not write. -/
theorem OnceCell.Ok.byte (hO : O.Ok S R W m) {md : OnceMode} {q : BitVec 64} (hq : O.ModeByte md q) :
    GBase S (O.Rg md R) (O.Wr md W) (O.Held md) m q ∧ ¬ O.Wr md W q ∧ ¬ scratchRet m S q ∨ InWords (md.blocks F) q := by
  have key : ∀ q, O.A q → ¬ W q ∧ ¬ scratchRet m S q := fun q hq ↦ ⟨fun h ↦ hO.off q (.inr (.inl h)) hq, fun h ↦ hO.off q (.inr (.inr (.inl h))) hq⟩
  cases md with
  | closed => exact .inl ⟨.inr (.inr (.inl (.inl hq))), fun h ↦ h.elim (key q (.inl hq)).1 fun h ↦ (nomatch h.1), (key q (.inl hq)).2⟩
  | run o => exact .inl ⟨.inr (.inr (.inl hq)), fun h ↦ h.elim (key q (.inl hq)).1 fun h ↦ hO.word q hq h.2, (key q (.inl hq)).2⟩
  | seen hs =>
    rcases hq with hq | hq | hq
    · exact .inl ⟨.inl (.inl (.inr (.inl hq))), fun h ↦ h.elim (key q (.inl hq)).1 fun h ↦ (nomatch h.1), (key q (.inl hq)).2⟩
    · exact .inl ⟨.inl (.inl (.inr (.inr hq))), fun h ↦ h.elim (key q (.inr hq)).1 fun h ↦ (nomatch h.1), (key q (.inr hq)).2⟩
    · exact .inr (inWords_append.mpr (.inr hq))

omit [Kraken.Labels] in
/-- The same bytes tell the same mode. -/
theorem OnceCell.modeAt_congr (hr : ∀ d d', (∀ q, O.V q ∨ InWords (O.H d) q → d'.get? q = d.get? q) → O.H d' = O.H d ∧ (O.I d → O.I d')) {md : OnceMode}
    {d d' : DataMem} (h : O.ModeAt md d) (he : ∀ q, O.ModeByte md q → d'.get? q = d.get? q) : O.ModeAt md d' := by
  have word : ∀ {d d' : DataMem}, (∀ q, InRange O.a 4 q → d'.get? q = d.get? q) → WordAt d O.a 4 0 → WordAt d' O.a 4 0 := fun he h ↦
    LocalJob.wordAt_congr h fun i hi ↦ he _ (inRange_at _ hi)
  cases md with
  | closed => exact fun hw ↦ h (word (fun q hq ↦ (he q hq).symm) hw)
  | run o => exact fun hw ↦ h (word (fun q hq ↦ (he q hq).symm) hw)
  | seen hs =>
    obtain ⟨h1, rfl, h3⟩ := h
    obtain ⟨e1, e2⟩ := hr d d' fun q hq ↦ he q (.inr hq)
    exact ⟨word (fun q hq ↦ he q (.inl hq)) h1, e1, e2 h3⟩

/-- The claim's own bytes are among those of each mode. -/
theorem OnceCell.rd_mode {md : OnceMode} {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (h : AllocRd S R W m bs q) :
    AllocRd S (O.Rd md R) (O.Wr md W) m bs q := h.imp .inl (Or.imp_left .inl)

/-- What the claim reads in the machine, in the ghost memory's terms. -/
theorem OnceCell.rd_ghost {md : OnceMode} {bs : List (BitVec 64 × Nat)} {q : BitVec 64} :
    AllocRd S (O.Rd md (RdF R F)) (O.Wr md W) m bs q ↔ AllocRd S (O.Rg md R) (O.Wr md W) m (bs ++ md.blocks F) q := by
  rw [OnceCell.rd_eq]; exact allocRd_shared

/-- The claim's own bytes in the machine are bytes of its ghost memory. -/
theorem OSim.own_rd {md : OnceMode} {g st : MachineState} {bs : List (BitVec 64 × Nat)} (h : OSim O F S tb R W m md g st bs) {q : BitVec 64}
    (hq : AllocRd S (RdF R F) W m bs q) : st.data.dmem.get? q = g.data.dmem.get? q := h.sim.rd q (OnceCell.rd_ghost.mp (OnceCell.rd_mode hq))

/-- The next state of the ghost run, whose memory has the same bytes where the mode is told, tells the same mode. -/
theorem OSim.next (hO : O.Ok S R W m) {md : OnceMode} {g g' st st' : MachineState} {bs bs' : List (BitVec 64 × Nat)} (h : OSim O F S tb R W m md g st bs)
    (hs : Sim S tb (O.Rg md R) (O.Wr md W) (O.Held md) m g' st' (bs' ++ md.blocks F))
    (he : ∀ q, O.ModeByte md q → g'.data.dmem.get? q = g.data.dmem.get? q) : OSim O F S tb R W m md g' st' bs' :=
  ⟨hs, OnceCell.modeAt_congr hO.read h.mode he⟩

end

section
variable [Host] {O : OnceCell} {F : List (BitVec 64 × Nat)} {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
  {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **More segment ends than the walk has calls**: the claim pauses at its end. -/
theorem OnceGo.more (hE : ∀ bs st d', End bs st → (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) →
      End bs ⟨{ st.data with dmem := d' }, st.pc⟩) (j : Nat) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (md : OnceMode) (st : MachineState),
    OnceGo O rt S tb R W m stop End k bs md st → OnceGo O rt S tb R W m stop End (k + j) bs md st
  | 0, bs, md, st, h => by
    have wait : ∀ (j : Nat) (st : MachineState), md.open? = none → End bs st → OnceGo O rt S tb R W m stop End j bs md st := by
      intro j
      induction j with
      | zero => intro st hm h; rw [OnceGo]; exact .done _ (.inr ⟨.refl _, hm, h⟩)
      | succ j ih =>
        intro st hm h
        rw [OnceGo]
        exact .done _ (.inr ⟨.refl _, .alloc (.pause fun d' hd _ _ ↦ ih _ hm (hE bs st d' h fun q hq ↦ hd q (OnceCell.rd_mode hq)))⟩)
    rw [OnceGo] at h
    rw [Nat.zero_add]
    exact .run (Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ wait j st1 h2.1 h2.2))
  | k + 1, bs, md, st, h => by
    rw [OnceGo] at h
    rw [show k + 1 + j = (k + j) + 1 by omega, OnceGo]
    refine Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ ?_)
    cases h2 with
    | alloc h => exact .alloc (h.mono fun bs' st' h3 ho hb ↦ OnceGo.more hE j k bs' md st' (h3 ho hb))
    | cell h => exact .cell (h.mono fun bs' md' st' h3 ↦ OnceGo.more hE j k bs' md' st' h3)

/-- **A ghost run in one mode is the claim's walk in the machine**, which goes on where the run ends (see the module's docstring). -/
theorem once_run (hO : O.Ok S R W m) (hsl : SmallLive rt) (hE : ∀ bs st d', End bs st → (∀ q, AllocRd S (RdF R F) W m bs q → d'.get? q = st.data.dmem.get? q) →
      End bs ⟨{ st.data with dmem := d' }, st.pc⟩) {md : OnceMode} {Q : MachineState → Prop} {g : MachineState}
    (h : Eventually (ClaimStep rt S tb (O.Rg md R) (O.Wr md W) (O.Held md) (md.blocks F) m) Q g)
    (hQ : ∀ g' bs' st', Q g' → OSim O F S tb R W m md g' st' bs' → ∃ k, OnceGo O rt S tb (RdF R F) W m stop End k bs' md st') :
    ∀ (bs : List (BitVec 64 × Nat)) (st : MachineState), OSim O F S tb R W m md g st bs → ∃ k, OnceGo O rt S tb (RdF R F) W m stop End k bs md st := by
  induction h with
  | done g hq => exact fun bs st hs ↦ hQ g bs st hq hs
  | step g mid hstep _ ih =>
    intro bs st hs
    obtain ⟨gd, gpc⟩ := g
    obtain ⟨sd, spc⟩ := st
    have hd := hs.sim.data
    have hp := hs.sim.pc
    dsimp only at hd hp
    subst hp
    generalize sd.dmem = d at hd
    subst hd
    have key : ∀ (bs' : List (BitVec 64 × Nat)) (st' : MachineState), ∃ k, (∃ g', mid g' ∧ OSim O F S tb R W m md g' st' bs') →
        OnceGo O rt S tb (RdF R F) W m stop End k bs' md st' := fun bs' st' ↦ by
      by_cases h' : ∃ g', mid g' ∧ OSim O F S tb R W m md g' st' bs'
      · obtain ⟨g', hm, hs'⟩ := h'
        obtain ⟨k, hk⟩ := ih g' hm bs' st' hs'
        exact ⟨k, fun _ ↦ hk⟩
      · exact ⟨0, fun h ↦ absurd h h'⟩
    rcases hstep with hstep | hstep
    · have hr := RunStepIn.pair hs.sim.pair hstep
      rw [← OnceCell.rd_eq] at hr
      obtain ⟨K, hK⟩ := state_bdd (fun st' k ↦ (∃ g', mid g' ∧ OSim O F S tb R W m md g' st' bs) → OnceGo O rt S tb (RdF R F) W m stop End k bs md st')
        (fun st' k j h h' ↦ .more hE j k bs md st' (h h')) fun st' ↦ key bs st'
      refine ⟨K, .run (.step _ _ hr fun st' ⟨d₁, hf, hm⟩ ↦ ?_)⟩
      rw [OnceCell.rd_eq] at hf
      obtain ⟨hs', hran, hsame⟩ := hs.sim.step hf
      refine .done _ (.inr ⟨hran, hK st' ⟨_, hm, hs.next hO hs' fun q hq ↦ hsame q (hO.byte hq)⟩⟩)
    · obtain ⟨f, hcall⟩ := hstep.lift hs.sim
      rw [← OnceCell.rd_eq] at hcall
      obtain ⟨K, hK⟩ := (state_bdd.prod Bdd.bool) (fun x k ↦ (∃ g', mid g' ∧ OSim O F S tb R W m md g' x.1 (f x.1 x.2)) →
        OnceGo O rt S tb (RdF R F) W m stop End k (f x.1 x.2) md x.1) (fun x k j h h' ↦ .more hE j k _ md x.1 (h h')) fun x ↦ key _ x.1
      refine ⟨K + 1, ?_⟩
      rw [OnceGo]
      refine .done _ (.inr ⟨.refl _, .alloc (hcall.mono fun bs' st' h' hoff hsh ↦ ?_)⟩)
      obtain ⟨⟨i, rfl⟩, h'⟩ := h'
      obtain ⟨g', h1, h2, h3⟩ := h' (fun b hb q hq hh ↦ hoff q ⟨b, hb, hq⟩ (OnceCell.held_B hh)) (hsh hsl)
      exact hK (st', i) ⟨g', h2, hs.next hO h1 fun q hq ↦ h3 q ((hO.byte hq).imp_left fun h ↦ ⟨h.1, h.2.2⟩)⟩

end

section
variable [Kraken.Labels] {S : Nat} {tb : BitVec 64} {R W X R' W' X' : BitVec 64 → Prop} {m : MachineData}

/-- **The ghost memory at the start of another mode**: from the ghost memory `d` whose blocks are `L`, the machine's state `st'` and the blocks `L'` that the
claim then holds, the ghost memory has the machine's bytes where the claim may read, and the old ghost memory's elsewhere. -/
theorem reghost {d : DataMem} {st' : MachineState} {bs' L' : List (BitVec 64 × Nat)} (hp : L'.Perm bs') (full : ∀ q, (d.get? q).isSome)
    (hole : ∀ q, GBase S R' W' X' m q → ¬ InHole q) (words : ∀ q, InWords bs' q → ¬ InHole q ∧ ¬ GBase S R' W' X' m q)
    (mapped : ∀ q, AllocRd S R' W' m bs' q → (st'.data.dmem.get? q).isSome) (dis : L'.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)
    (blk : ∀ b ∈ L', NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 62 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64) :
    ∃ (d' : DataMem) (σ' : RtState), Sim S tb R' W' X' m ⟨{ st'.data with dmem := d' }, st'.pc⟩ st' bs' ∧ GInv S tb R' W' X' m σ' d' ∧ LiveApart σ' d' ∧
      σ'.live = L' ∧ (∀ q, AllocRd S R' W' m bs' q → d'.get? q = st'.data.dmem.get? q) ∧ (∀ q, InHole q → d'.get? q = some (markByte L' q)) ∧
      (∀ q, ¬ InHole q → ¬ AllocRd S R' W' m bs' q → d'.get? q = d.get? q) ∧ ∀ q, (d'.get? q).isSome := by
  classical
  obtain ⟨d', hd⟩ := exists_mem fun q ↦ if InHole q then some (markByte L' q) else if AllocRd S R' W' m bs' q then st'.data.dmem.get? q else d.get? q
  have rd_hole : ∀ q, AllocRd S R' W' m bs' q → ¬ InHole q := fun q hq ↦ (allocRd_iff.mp hq).elim (fun h ↦ hole q (.inl h)) fun h ↦ (words q h).1
  have h1 : ∀ q, AllocRd S R' W' m bs' q → d'.get? q = st'.data.dmem.get? q := fun q hq ↦ by rw [hd, ite_eq_right (rd_hole q hq), ite_eq_left hq]
  have h2 : ∀ q, InHole q → d'.get? q = some (markByte L' q) := fun q hq ↦ by rw [hd, ite_eq_left hq]
  have h3 : ∀ q, ¬ InHole q → ¬ AllocRd S R' W' m bs' q → d'.get? q = d.get? q := fun q hq hn ↦ by rw [hd, ite_eq_right hq, ite_eq_right hn]
  have h4 : ∀ q, (d'.get? q).isSome := fun q ↦ by
    by_cases hh : InHole q
    · rw [h2 q hh]; rfl
    · by_cases hr : AllocRd S R' W' m bs' q
      · rw [h1 q hr]; exact mapped q hr
      · rw [h3 q hh hr]; exact full q
  let σ' : RtState := ⟨fun q ↦ ¬ GBase S R' W' X' m q ∧ ¬ InWords L' q, L', fun i ↦ if i = 0 then tb else 0, fun _ ↦ 0, fun _ ↦ 0⟩
  have hi : GInv S tb R' W' X' m σ' d' := ⟨fun q ↦ .rfl, fun q hq ↦ ⟨fun h ↦ hole q h hq, fun h ↦ (words q (h.perm hp)).1 hq⟩,
    fun q hq h ↦ (words q (h.perm hp)).2 hq, h2, fun q _ ↦ h4 q, fun _ ↦ rfl, fun _ ↦ rfl, fun b hb ↦ (blk b hb).2.2.1⟩
  have hla : LiveApart σ' d' := ⟨fun b hb i hi ho ↦ ho.2 ⟨b, hb, inRange_at _ hi⟩, dis, fun b hb ↦ ⟨fun i _ ↦ h4 _,
    have h := blk b hb; ⟨h.1, h.2.1, Nat.lt_trans h.2.2.1 (by decide), h.2.2.2⟩⟩⟩
  exact ⟨d', σ', ⟨rfl, rfl, fun q hq ↦ (h1 q hq).symm, fun q _ ↦ h4 q, σ', hi, hla, hp⟩, hi, hla, rfl, h1, h2, h3, h4⟩

end

end

#guard_axioms once_run
#guard_axioms reghost

end ProverAsm.Runtime
