module

public import ProverAsm.Bus.X64.Products.RL.E.Steps
public import ProverAsm.Bus.X64.Products.RL.Dispatch
public import ProverAsm.Bus.X64.Products.Chunks.Facts
public import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# `gkr::prove_products_with`: `RL`'s part e, `drain_into_slots` on this thread (`c967 → j969`)

The dispatcher runs every task of `vertical::fold`'s job itself at 8129 (the trampoline `0`, as
worker `w0` below the slots' count `T`, `slot_inline`), through `RL.rl_dispatchS`:

- `vfold_eff_same`: the claim's effect changes only the slots and the trees' output groups
  (`vfoldW`);
- `xs_dispatch`: `XS` across the dispatch (`Owns.dispatch`, every block part e holds nonempty);
- `VSite`: what the job's contract needs at the call that part e's facts do not give yet (the job's
  inputs and their bytes, the `tls_index` and the `WORKER_ID` cell off the runtime's state);
- `c967_j969`: from `c967` to `j969`, or a stop.
-/

namespace ProverAsm.Bus.X64.Products.RL.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Contract.Bus.Callees (LaneReps)
open R BIN RL

set_option Elab.async false

@[expose] public section

/-! ### The job's writes -/

/-- A byte of the `m` bytes at offset `k` of the `n` bytes from `a`, which do not wrap, is one of
them. -/
theorem inRange_off_le {a p : BitVec 64} {n k m : Nat} (hnw : NoWrap a n) (hk : k + m ≤ n)
    (h : InRange (off a k) m p) : InRange a n p := by
  unfold InRange at h ⊢
  unfold NoWrap at hnw
  have hm : 0 < m := by omega
  rw [ChunksView.toNat_sub_off a p (by omega)] at h
  have := (p - a).isLt
  by_cases hx : k ≤ (p - a).toNat
  · rw [show (p - a).toNat + (2 ^ 64 - k) = ((p - a).toNat - k) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- Writes that each keep the bytes outside `R` keep them in sequence. -/
theorem foldl_same {α : Type} {R : BitVec 64 → Prop} {f : DataMem → α → DataMem} (l : List α)
    (hf : ∀ x ∈ l, ∀ d, SameOutside d (f d x) R) (d : DataMem) : SameOutside d (l.foldl f d) R := by
  induction l generalizing d with
  | nil => intro p _; rfl
  | cons x l ih =>
    intro p hp
    rw [List.foldl_cons, ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (f d x) p hp,
      hf x (List.mem_cons_self ..) d p hp]

/-- `putBytes` keeps the bytes outside those it writes. -/
theorem putBytes_same (d : DataMem) (a : BitVec 64) (bs : List UInt8) (hn : bs.length ≤ 2 ^ 64) :
    SameOutside d (putBytes d a bs) (InRange a bs.length) := fun p hp => by
  rw [ChunksView.get?_putBytes d a p bs hn]
  split
  · exact absurd ‹_› hp
  · rfl

theorem foldl_zipWith_length {f : Nat → List E} (l : List Nat) (acc : List E) :
    (l.foldl (fun acc i ↦ List.zipWith (· + ·) acc (f i)) acc).length ≤ acc.length := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons i l ih => exact (ih _).trans (by rw [List.length_zipWith]; exact Nat.min_le_left _ _)

theorem vals_length [Kraken.Labels] (y : SlotView) (d : DataMem) (a : BitVec 64) :
    (y.vals d a).length = y.k := by
  unfold SlotView.vals
  split <;> simp

/-- **A claim's effect on its slot** changes only the slot's `8 + 24 k` bytes. -/
theorem slotEff_same [Kraken.Labels] (y : SlotView) (hk : 8 + 24 * y.k ≤ 2 ^ 64) (val : Nat → List E) (c : Claim)
    (d : DataMem) :
    SameOutside d (y.slotEff val c d) (InRange (y.slot c.worker) (8 + 24 * y.k)) := by
  unfold SlotView.slotEff
  dsimp only
  have hl := foldl_zipWith_length (f := val) (List.range' c.start (c.stop - c.start)) (y.vals d (y.slot c.worker))
  rw [vals_length] at hl
  have hw8 : (LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64)).length = 8 := by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  intro p hp
  refine putBytes_same _ _ _ ?_ p fun h => hp ?_
  · rw [List.length_append, LayoutTables.esBytes_length, hw8]
    omega
  · unfold InRange at h ⊢
    rw [List.length_append, LayoutTables.esBytes_length, hw8] at h
    omega

/-- A group a task of `vertical::fold` folds is below its tree's output count. -/
theorem vfoldGroups_lt {inputs : Fin 3 → Vertical.Input} {i : Nat} {j : Fin 3 × Nat}
    (h : j ∈ vfoldGroups inputs i) : j.2 < Vertical.nOutOf inputs j.1 := by
  unfold vfoldGroups at h
  dsimp only at h
  split at h
  · rename_i ht
    simp only [List.mem_map, List.mem_filter, List.mem_range'_1] at h
    obtain ⟨g, ⟨⟨hg0, hg⟩, -⟩, rfl⟩ := h
    have hv : vNOut inputs ((vfoldTasks (vNOut inputs)).getD i (0, 0)).1 = Vertical.nOutOf inputs ⟨_, ht⟩ := by
      rw [vNOut]
      split
      · rfl
      · contradiction
    have : g < vNOut inputs ((vfoldTasks (vNOut inputs)).getD i (0, 0)).1 := by omega
    rw [hv] at this
    exact this
  · simp at h

/-- **A task of `vertical::fold`** writes only its trees' output groups (`vfoldW`). -/
theorem vfold_out_same {Rp : LaneReps} (enc : GroupEnc Rp) (inputs : Fin 3 → Vertical.Input) (r : E)
    (dst : Fin 3 → BitVec 64) (hnw : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    (i : Nat) (d : DataMem) :
    SameOutside d ((vfoldGroups inputs i).foldl (fun d j ↦ putBytes d (vfoldOut dst j).1
      (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) d) (vfoldW inputs dst) :=
  foldl_same _ (fun j hj d p hp => putBytes_same _ _ _ (by rw [enc.length]; omega) p fun h => hp
    ⟨j.1, inRange_off_le (k := 1536 * j.2) (hnw j.1)
      (by rw [enc.length]; have := vfoldGroups_lt hj; omega) h⟩) d

/-- **A claim of `vertical::fold`'s job** (`VFoldJobSpec`'s effect) of worker `w < T` changes only
the slots and the trees' output groups. -/
theorem vfold_eff_same [Kraken.Labels] {Rp : LaneReps} (enc : GroupEnc Rp) {y : SlotView} (hy : y.stride = 384)
    (hk : y.k = 12) (hs : NoWrap y.slots (384 * y.T)) {inputs : Fin 3 → Vertical.Input} {r : E}
    {eq : SplitEq} {dst : Fin 3 → BitVec 64} (hnw : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t))
    {c : Claim} (hw : c.worker < y.T) (d : DataMem) :
    SameOutside d (y.slotEff (fun i ↦ (List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t)) c
      (loopEff (fun i d ↦ (vfoldGroups inputs i).foldl (fun d j ↦ putBytes d (vfoldOut dst j).1
        (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) d) c d))
      (fun p => y.Slots p ∨ vfoldW inputs dst p) := fun p hp => by
  have h1 : ¬InRange (y.slot c.worker) (8 + 24 * y.k) p := fun h => hp (.inl (by
    show InRange y.slots (y.stride * y.T) p
    rw [hy]
    rw [SlotView.slot, hy, hk] at h
    exact inRange_off_le hs (by omega) h))
  rw [slotEff_same _ (by rw [hk]; omega) _ _ _ p h1]
  exact foldl_same _ (fun i _ d => vfold_out_same enc inputs r dst hnw i d) d p fun h => hp (.inr h)

/-! ### Part e's blocks across the dispatch -/

theorem vblk_pos {sz : Nat} (hs : 0 < sz) {cap ptr : BitVec 64} {b : BitVec 64 × Nat}
    (hb : b ∈ vblk sz cap ptr) : 0 < b.2 := by
  unfold vblk at hb
  split at hb
  · simp at hb
  · rw [List.mem_singleton] at hb
    subst hb
    exact Nat.mul_pos hs (pos_of_ne ‹_›)

theorem grpE_pos {g : Nat → BitVec 64} {n t : Nat} (hc : (g (1205 + 10 * t)).toNat ≤ n)
    {b : BitVec 64 × Nat} (hb : b ∈ grpE g n t) : 0 < b.2 := by
  unfold grpE at hb
  split at hb
  · simp at hb
  · rw [List.mem_singleton] at hb
    subst hb
    have := pos_of_ne ‹_›
    dsimp only
    omega

/-- **The blocks part e holds from the slots' block on are nonempty.** -/
theorem xsBlocks_pos {g : Nat → BitVec 64} {cap : Nat → Nat} (hcap : ∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) :
    ∀ b ∈ vblk 384 (g 1408) (g 1407) ++ eBlocks g cap, 0 < b.2 := by
  intro b hb
  simp only [eBlocks, treeE, vrB, seB, List.mem_append, or_assoc] at hb
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    first | exact vblk_pos (by decide) h | exact grpE_pos (hcap _ (by decide)) h

/-- **`XS` across a dispatch** (`RtStep` from the lines `L` the scratches hold to `L'`), the ghosts
`rlKeep`, `glKeep` and `slKeep` keep kept (`Owns.dispatch`). -/
theorem xs_dispatch [Kraken.Labels] {rt : Runtime} {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop}
    {σ σ' : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData} {L L' : Nat → BitVec 64 × Nat}
    (h : XS T sc bk σ g d) (hg : ∀ j, rlKeep j = true → g' j = g j) (hgl : ∀ j, glKeep j = true → g' j = g j)
    (hsl : ∀ j, slKeep j = true → g' j = g j) (hla : LiveApart σ d.dmem)
    (hts : TlsScratch σ T sc.tbs sc.off L d.dmem) (hs : RtStep rt T sc.tbs sc.off σ L σ' L' d d') :
    XS T sc bk σ' g' d' := by
  obtain ⟨cap, hcap, h8, hzs, hT, ho⟩ := xs_carry (d' := d) hg hgl hsl (fun _ _ _ _ => rfl) (fun _ h => h) h
  exact ⟨cap, hcap, h8, hzs, hT, ho.dispatch (xsBlocks_pos hcap) hla hts hs⟩

/-- The slots' block, with a slot: a block part e holds (`XS`). -/
theorem xs_slot {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g : Nat → BitVec 64}
    {d : MachineData} (hx : XS T sc bk σ g d) (hT : 0 < T) :
    ∃ cap : Nat → Nat, (∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t) ∧
      (g 1407, 384 * T) ∈ vblk 384 (g 1408) (g 1407) ∧
      Owns bk T sc (vblk 384 (g 1408) (g 1407) ++ eBlocks g cap) σ d.dmem := by
  obtain ⟨cap, hcap, h8, -, h3, ho⟩ := hx
  have h0 : g 1408 ≠ 0 := fun e => by rw [h8] at e; rw [e] at h3; simp at h3; omega
  refine ⟨cap, hcap, ?_, ho⟩
  rw [vblk_ne h0, h8, h3]
  exact List.mem_singleton_self _

/-- Tree `t`'s groups' block, its halved count not `0`, is one part e holds (`eBlocks`). -/
theorem grp_mem {g : Nat → BitVec 64} {cap : Nat → Nat} (t : Fin 3) (h0 : g (1205 + 10 * t.val) ≠ 0) :
    (g (1207 + 10 * t.val), 1536 * cap t.val) ∈ eBlocks g cap := by
  have hg : (g (1207 + 10 * t.val), 1536 * cap t.val) ∈ grpE g (cap t.val) t.val := by
    unfold grpE
    split
    · exact absurd ‹_› h0
    · exact List.mem_singleton_self _
  have ht : (g (1207 + 10 * t.val), 1536 * cap t.val) ∈ treeE g cap t.val := List.mem_append_right _ hg
  unfold eBlocks
  have h3 : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases h3 with h3 | h3 | h3 <;> rw [h3] at ht ⊢
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht))
  · exact List.mem_append_left _ (List.mem_append_right _ ht)

/-- **A block part e holds**, live and allowed, not the slots' block `s`, none of the scratches'
lines `L`, holding `p`. -/
def Held (bk : BitVec 64 × Nat → Prop) (σ : RtState) (T : Nat) (L : Nat → BitVec 64 × Nat)
    (s : BitVec 64 × Nat) (p : BitVec 64) : Prop :=
  ∃ b ∈ σ.live, bk b ∧ b ≠ s ∧ (∀ i < T, 0 < (L i).2 → b ≠ lineBlock (L i)) ∧ InRange b.1 b.2 p

/-- **Tree `t`'s output groups** (`n` of them at `g (1207 + 10 t)`, `n` its halved count) are in the
block a part holds for its groups (`grp_mem`, the blocks `pre ++ eBlocks g cap`), none of the
scratches' lines (`NoLine`), not `s` (a block of `pre`, at address `0` or empty); that block does not
wrap. -/
theorem grp_held [Kraken.Labels] {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : DataMem} {pool wp cell : BitVec 64} {L : Nat → BitVec 64 × Nat}
    {pre : List (BitVec 64 × Nat)} {cap : Nat → Nat} (hcap : ∀ t < 3, (g (1205 + 10 * t)).toNat ≤ cap t)
    (ho : Owns bk T sc (pre ++ eBlocks g cap) σ d) (hpr : PoolReady σ T pool wp cell { sc with lines := L } d)
    (hla : LiveApart σ d) {s : BitVec 64 × Nat} (hs : s ∈ pre ∨ s.1 = 0 ∨ s.2 = 0) (t : Fin 3) :
    NoWrap (g (1207 + 10 * t.val)) (1536 * (g (1205 + 10 * t.val)).toNat) ∧
      ∀ p, InRange (g (1207 + 10 * t.val)) (1536 * (g (1205 + 10 * t.val)).toNat) p → Held bk σ T L s p := by
  by_cases h0 : g (1205 + 10 * t.val) = 0
  · refine ⟨by
      unfold NoWrap
      rw [h0]
      have h1 := (g (1207 + 10 * t.val)).isLt
      have h2 : (0 : BitVec 64).toNat = 0 := rfl
      omega, fun p hp => ?_⟩
    rw [h0] at hp
    unfold InRange at hp
    simp at hp
  have hct := hcap t.val t.isLt
  have hmem := grp_mem (cap := cap) t h0
  have hm' := List.mem_append_right pre hmem
  obtain ⟨hlv, hbk⟩ := ho.live _ hm'
  have hnw := (hla.2.2 _ hlv).2.1
  have hpos : 0 < 1536 * cap t.val := by have := pos_of_ne h0; omega
  refine ⟨by unfold NoWrap at hnw ⊢; dsimp only at hnw; omega, fun p hp => ⟨_, hlv, hbk, fun e => ?_,
    fun i hi h0' e => NoLine.ne ho.noLine hm' hpr hi h0' e.symm, ?_⟩⟩
  · rcases hs with hs | hs | hs
    · exact List.disjoint_of_nodup_append ho.nodup hs (e ▸ hmem)
    · exact (hla.2.2 _ hlv).2.2.1 ((congrArg Prod.fst e).trans hs)
    · have := (congrArg Prod.snd e).trans hs
      dsimp only at this
      omega
  · unfold InRange at hp ⊢
    dsimp only
    omega

/-- **Tree `t`'s output groups** at a cut with the slots' block (`XS`): `grp_held`, apart from the
slots' block. -/
theorem xs_grp [Kraken.Labels] {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} {pool wp cell : BitVec 64} {L : Nat → BitVec 64 × Nat}
    (hx : XS T sc bk σ g d) (hpr : PoolReady σ T pool wp cell { sc with lines := L } d.dmem)
    (hla : LiveApart σ d.dmem) (t : Fin 3) :
    NoWrap (g (1207 + 10 * t.val)) (1536 * (g (1205 + 10 * t.val)).toNat) ∧
      ∀ p, InRange (g (1207 + 10 * t.val)) (1536 * (g (1205 + 10 * t.val)).toNat) p →
        Held bk σ T L (g 1407, 384 * T) p := by
  obtain ⟨cap, hcap, h8, -, h3, ho⟩ := hx
  refine grp_held hcap ho hpr hla ?_ t
  by_cases hT : T = 0
  · exact .inr (.inr (by rw [hT]))
  · have h0' : g 1408 ≠ 0 := fun e' => by rw [h8] at e'; rw [e'] at h3; simp at h3; omega
    left
    rw [vblk_ne h0', h8, h3]
    exact List.mem_singleton_self _

/-- **Tree `t`'s output groups** at a cut without the slots' block (`XE`): `grp_held`. -/
theorem xe_grp [Kraken.Labels] {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
    {g : Nat → BitVec 64} {d : MachineData} {pool wp cell : BitVec 64} {L : Nat → BitVec 64 × Nat}
    (hx : XE T sc bk σ g d) (hpr : PoolReady σ T pool wp cell { sc with lines := L } d.dmem)
    (hla : LiveApart σ d.dmem) (t : Fin 3) :
    NoWrap (g (1207 + 10 * t.val)) (1536 * (g (1205 + 10 * t.val)).toNat) ∧
      ∀ p, InRange (g (1207 + 10 * t.val)) (1536 * (g (1205 + 10 * t.val)).toNat) p → Held bk σ T L (0, 0) p :=
  let ⟨_, hcap, ho⟩ := hx
  grp_held (pre := []) hcap ho hpr hla (.inr (.inl rfl)) t

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A byte of a block part e holds** (`Held`), the runtime at `σ` along the dispatch, the pool
ready with the lines `L`: memory a call may change at the entry or a block it may free, none of
`PoolReady`'s bytes, off the runtime's state (`OffRt`), mapped, none of the runtime's, apart from its
GOT slots. -/
theorem held_facts (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d : MachineData} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d) {L : Nat → BitVec 64 × Nat}
    (hpr : PoolReady σ T pool wp cell { sc with lines := L } d.dmem) {s : BitVec 64 × Nat} {p : BitVec 64}
    (h : Held (Blk σ0 m0 T pool wp cell sc a) σ T L s p) :
    (RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p) ∧ ¬PoolFoot T pool wp cell sc p ∧
      OffRt σ T sc.tbs sc.off L p ∧ (d.dmem.get? p).isSome ∧ ¬σ.own p ∧ GotApart p 1 := by
  obtain ⟨b, hbl, hbk, -, hnl, hin⟩ := h
  have hla := hrt.2.1.1
  refine ⟨(hbk.1 p hin).2, (hbk.1 p hin).1, BL.offRt_live hpre hrt hpr hbl hnl hin (hbk.1 p hin).2, ?_, ?_,
    fun l hl i hi hx => hrt.2.1.2.2.1 b hbl l hl i hi (by rw [BL.inRange_one hx]; exact hin)⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
    exact (hla.2.2 b hbl).1 i hi
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
    exact hla.1 b hbl i hi

end

/-! ### The call -/

/-- **`vertical::fold`'s inputs at a call from the local area at `l`**, its environment at offset `o`,
the ghosts `g`, the runtime at `σ` with the scratches' lines `L`, memory `d`: tree `t`'s output groups
at its groups' block (ghost `1207 + 10 t`), as many as its halved count (`1205 + 10 t`), 32-aligned;
the `SplitEq` fits them; each input read as the code reads it; the environment read from the bytes
`inp` (`Reads`), each mapped, none an output's, in the local area, the constants or a block part e
holds but `s` (`Held`). -/
def VIn [Kraken.Labels] (Rp : LaneReps) (T : Nat) (bk : BitVec 64 × Nat → Prop) (l : BitVec 64) (o : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (L : Nat → BitVec 64 × Nat) (s : BitVec 64 × Nat) (d : DataMem)
    (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64)
    (inp : BitVec 64 → Prop) : Prop :=
  (∀ t : Fin 3, dst t = g (1207 + 10 * t.val) ∧ Vertical.nOutOf inputs t = (g (1205 + 10 * t.val)).toNat ∧
      (dst t).toNat % 32 = 0 ∧ EqFits eq (Vertical.nOutOf inputs t) ∧ VInputOk (inputs t)) ∧
    Reads inp (fun d ↦ VFoldEnvAt Rp inp d (off l o) inputs r eq dst) d ∧
    ∀ p, inp p → (d.get? p).isSome ∧ ¬vfoldW inputs dst p ∧
      (InRange l 3072 p ∨ RodataBytes p ∨ Held bk σ T L s p)

/-- **What `vertical::fold`'s job needs at its dispatch on this thread** (8129) that part e's facts
do not give yet: its inputs (`VIn`, the environment at 2128, the slots' block apart), the tasks the
chunks' count (1401), the `tls_index` in place, the slots not reaching the top of memory, the
`tls_index`'s and the `WORKER_ID` cell's bytes off the runtime's state (`OffRt`), off the entry's
stack and off the slots. -/
def VSite [Kraken.Labels] (Rp : LaneReps) (S T : Nat) (sc : Scratches) (bk : BitVec 64 × Nat → Prop)
    (cell : BitVec 64) (m0 : MachineData) (l : BitVec 64) (g : Nat → BitVec 64) (σ : RtState)
    (L : Nat → BitVec 64 × Nat) (d : DataMem) : Prop :=
  ∃ (inputs : Fin 3 → Vertical.Input) (r : E) (eq : SplitEq) (dst : Fin 3 → BitVec 64) (inp : BitVec 64 → Prop),
    VIn Rp T bk l 2128 g σ L (g 1407, 384 * T) d inputs r eq dst inp ∧
    (g 1401).toNat = (vfoldTasks (vNOut inputs)).length ∧
    TlsIndexAt d ∧ (g 1407).toNat + 384 * T < 2 ^ 64 ∧
    ∀ p, InRange (addrOf tlsIndex) 16 p ∨ InRange cell 8 p →
      ¬σ.own p ∧ GotApart p 1 ∧ (∀ i < T, ¬InScratch (scratchCell (sc.tbs i) sc.off) (L i) p) ∧
        ¬scratchRet m0 S p ∧ ¬InRange (g 1407) (384 * T) p

/-- A byte of the job's view's words: at `l + o`, `o` from 672 to 3072. -/
theorem jobY_word_off (l s : BitVec 64) (T : Nat) {w : BitVec 64 × Nat} (hw : w ∈ (jobY l s T).words)
    {i : Nat} (hi : i < 8) : ∃ o, 672 ≤ o ∧ o < 3072 ∧ w.1 + BitVec.ofNat 64 i = off l o := by
  simp only [SlotView.words, jobY, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1680 + i, by omega, by omega, off_off l 1680 i⟩
  · exact ⟨1688 + i, by omega, by omega, by show off (off (off l 1680) 8) i = _; rw [off_off, off_off]; exact congrArg (off l) (by omega)⟩
  · exact ⟨672 + i, by omega, by omega, off_off l 672 i⟩
  · exact ⟨680 + i, by omega, by omega, by show off (off (off l 672) 8) i = _; rw [off_off, off_off]; exact congrArg (off l) (by omega)⟩
  · exact ⟨688 + i, by omega, by omega, by show off (off (off l 672) 16) i = _; rw [off_off, off_off]; exact congrArg (off l) (by omega)⟩
  · exact ⟨2448 + i, by omega, by omega, off_off l 2448 i⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- A constant's byte is no memory a call may change at the entry nor a block it may free. -/
theorem rodata_not_heap (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {p : BitVec 64}
    (h : RodataBytes p) : ¬(RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p) := by
  obtain ⟨-, hno, hmap, -, hna, hnsc⟩ := E.rodata_not hpre h
  rintro ((ho | hu | hl) | hf)
  · exact hno ho
  · rw [Option.isNone_iff_eq_none.mp hu] at hmap
    cases hmap
  · exact hnsc (blocks_regions (line_blocks hl))
  · exact hna (freed_regions hf)

/-- A byte of the local area (`LocOk`) is on the entry's stack. -/
theorem loc_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {l : BitVec 64} (hl : LocOk m0 l) {p : BitVec 64} (hp : InRange l 3072 p) : scratchRet m0 S p := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have := (rspOf m0).isLt
  obtain ⟨-, hl1, hl2⟩ := hl
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
  rw [scratchRet_iff hs]
  omega

/-- **From `c967` to `j969`, or a stop** (`drain_into_slots` at 8129): with no chunk the walk to
`j969`; else the dispatcher's own claim of every task of `vertical::fold`'s job (`VFoldJobSpec`,
`slot_inline`) as its worker `w0` below `T` (`PoolReady`'s bound, `hwid`), the job's view at
`c967` (`c967_view`), its inputs from `VSite` (`hsite`), across the dispatch by `rl_dispatchS`:
the claim's effect in the slots and the trees' output groups (`vfold_eff_same`), blocks part e holds;
`XS` after it by `xs_dispatch`. The entry's live blocks are nonempty (`h0`); the constants are apart
from the GOT slots (`rodata_got`). -/
theorem c967_j969 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S)
    -- ← RtPre LiveMapped (4b83a712b9)
    (h0 : ∀ b ∈ σ0.live, 0 < b.2) {Rp : LaneReps}
    {enc : GroupEnc Rp} (hjob : VFoldJobSpec Rp enc rt Sr sc.off cell)
    -- ← a-workertls f2ca2f91e7
    (hwid : ∀ σ sc' d, PoolReady σ T pool wp cell sc' d → ∃ w0, WordAt d cell 8 w0 ∧ w0 < T)
    (hsite : ∀ (g : Nat → BitVec 64) (d : MachineData) σ L, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d →
      PoolReady σ T pool wp cell { sc with lines := L } d.dmem →
      XS T sc (Blk σ0 m0 T pool wp cell sc a) σ g d → g 1401 ≠ 0 →
      VSite Rp S T sc (Blk σ0 m0 T pool wp cell sc a) cell m0 (g 24) g σ L d.dmem)
    {st : MachineState} (hA : AtE k rt S σ0 T pool wp cell dtpoff sc a m0 c967 st) :
    Eventually (step1 Host.exe) (fun st' => AtE k rt S σ0 T pool wp cell dtpoff sc a m0 j969 st' ∨ AtStop st')
      st := by
  obtain ⟨g, hA⟩ := hA
  cases hw : run code jumpTargets stopsE c967.i c967.S with
  | none => have := weC967; rw [hw] at this; cases this
  | some lv =>
    have hok := weC967
    have hgl := glC967
    have hlb := lbC967
    have hcr := crC967
    have hcd := cdC967
    have hli := liC967
    rw [hw] at hok hgl hlb hcr hcd hli
    refine rl_walkR hp hpre hS c967_plain (by simp [j969_plain]) hA hw hok (fun _ h => absurd h List.not_mem_nil)
      (X' := fun B => xeAt T sc (Blk σ0 m0 T pool wp cell sc a) B.i)
      (fun _ hlf B hB hst _ _ _ _ hg _ hcl hx => by
        simp only [List.mem_singleton] at hB
        subst hB
        exact xeAt_carry (by decide) (by decide) (by decide) (by decide) hg
          (fun _ hj => gOf_keep (glOk_at hgl hlf (List.mem_singleton_self _) hst hj)) hcl (fun _ h => h) hx)
      (fun h => absurd rfl h)
      (fun B hB _ g' h => by simp only [List.mem_singleton] at hB; subst hB; exact .done _ (.inl ⟨g', h⟩))
      ?_ (fun _ _ _ hn => absurd hn List.not_mem_nil)
    rintro lf hlf lb C hC hs he st1 ⟨hm, hc, hpc⟩
    simp only [List.mem_singleton] at hC
    subst hC
    rw [hs] at hpc
    have hlb' : lb = trampoline 0 := lbOk_leaf hlb hlf hs
    subst hlb'
    obtain ⟨hkeys, -, hp26, hkp, -, hlim, hrsp, hregs⟩ := callR_leaf hcr hlf hs
    have hcN : callN j969.i lf.stop = true := by rw [hs]; simp [callN]
    have hn0 : g 1401 ≠ 0 := c1401_false (mem_of_allOf hc (cdOk_leaf hcd hlf hcN))
    have hlr := limIn_leaf hli hlf hcN
    let env := c967.envAt k g st.data
    have hb := hA.p.1
    have hl := hb.loc
    have hs0 := pre_stack hpre
    have := hs0.1
    have := hs0.2.1
    have := hl.2.1
    have := hl.2.2
    have := (rspOf m0).isLt
    have hl3 : NoWrap (g 24) 3072 := by unfold NoWrap; omega
    have h8 : c967.rs[8]? = some (24, 3072) := by rw [c967_plain.rs]; rfl
    have h9 : c967.rs[9]? = some (25, 8) := by rw [c967_plain.rs]; rfl
    have eb : env.base 8 = g 24 := Env.base_eq (R.regions_some h8)
    have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call c967_plain.std hm hrsp
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hso1 : SameOutside st.data.dmem st1.data.dmem (InLim env (limOf lf.S)) :=
      hm.sameOutside_within hA.wf (E.writes_of_call he)
    /- the leaf writes only its return slot, below the local area, on the entry's stack -/
    have hret : ∀ x, InLim env (limOf lf.S) x → x.toNat < (g 24).toNat ∧ scratchRet m0 S x := by
      intro x hx
      have hx9 : InLim env [(9, 0, 8)] x := by
        obtain ⟨q, hq, h⟩ := hx
        exact ⟨q, hlr q hq, h⟩
      refine ⟨?_, E.stackLim_scratch hpre hS c967_plain.std hA.fixed hb (lim := [(9, 0, 8)]) (by decide) hx9⟩
      obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx9
      obtain rfl := List.mem_singleton.mp hq
      have e9 : env.regions[9]? = some (g 25, 8) := R.regions_some h9
      change env.regions[9]? = some (b, sz) at hrb
      rw [e9] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      have hr25 : (g 25).toNat = (g 24).toNat - 8 := by rw [hb.ret, toNat_sub_ofNat (by omega)]
      simp only at h1 h2
      omega
    refine Eventually.mono (rl_dispatchS hpre hS h0 hSr c967_plain (by decide) j969_plain hA hm hrsp hpc
        (σs := σOf [] c967 j969 lf.S) (p := pOf (σOf [] c967 j969 lf.S) [] c967 j969) (lim := limOf lf.S)
        he hp26 hkeys (fun j hj => rlKeep_lookup hkp (rlKeep_PRG hj))
        (fun q hq => hlim q (List.mem_append_left _ hq))
        (X' := xeAt T sc (Blk σ0 m0 T pool wp cell sc a) j969.i) ?_) fun s h => h.imp_left fun h => ⟨_, h⟩
    intro σ L hrt hpr hLi hc1 hx
    rw [xeAt_S0 (i := c967.i) (by decide) (by decide) (by decide)] at hx
    have hx1 : XS T sc (Blk σ0 m0 T pool wp cell sc a) σ g st1.data := by
      obtain ⟨cap, hcap, h8', hzs, hT, ho⟩ := hx
      exact ⟨cap, hcap, h8', hzs, hT, ho.keep hc1 fun _ h => h⟩
    have hla := hrt.2.1.1
    obtain ⟨inputs, r, eq, dst, inp, ⟨hdst, henv, hinp⟩, hn, htls, hslot, htc⟩ :=
      hsite g st1.data σ L hrt hpr hx1 hn0
    obtain ⟨w0, hcw, hw0⟩ := hwid σ _ _ hpr
    /- the slots: a block part e holds, its bytes the heap's, none of the stack -/
    have hsl : ∀ p, InRange (g 1407) (384 * T) p → (g 1407, 384 * T) ∈ σ.live ∧
        Blk σ0 m0 T pool wp cell sc a (g 1407, 384 * T) ∧ (∀ i < T, 0 < (L i).2 → (g 1407, 384 * T) ≠ lineBlock (L i)) := by
      intro p hp
      have hT : 0 < T := by unfold InRange at hp; omega
      obtain ⟨cap, -, hm', ho⟩ := xs_slot hx1 hT
      exact ⟨(ho.live _ (List.mem_append_left _ hm')).1, (ho.live _ (List.mem_append_left _ hm')).2,
        fun i hi h0' e => NoLine.ne ho.noLine (List.mem_append_left _ hm') hpr hi h0' e.symm⟩
    have hslh : ∀ p, InRange (g 1407) (384 * T) p → RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p :=
      fun p hp => ((hsl p hp).2.1.1 p hp).2
    have hheld : ∀ p, Held (Blk σ0 m0 T pool wp cell sc a) σ T L (g 1407, 384 * T) p →
        (RtMem σ0 T sc.lines m0.dmem p ∨ InRegions (freedB a) p) ∧ ¬PoolFoot T pool wp cell sc p ∧
          ¬InRange (g 1407) (384 * T) p ∧ OffRt σ T sc.tbs sc.off L p ∧ (st1.data.dmem.get? p).isSome := by
      intro p hh
      obtain ⟨h1, h2, h3, h4, -⟩ := held_facts hpre hrt hpr hh
      obtain ⟨b, hbl, -, hne, -, hin⟩ := hh
      exact ⟨h1, h2, fun hs' => BL.apart_live hla hbl (hsl p hs').1 hne hin hs', h3, h4⟩
    /- the trees' output groups -/
    have hW : ∀ p, vfoldW inputs dst p → Held (Blk σ0 m0 T pool wp cell sc a) σ T L (g 1407, 384 * T) p := by
      rintro p ⟨t, hp⟩
      rw [(hdst t).1, (hdst t).2.1] at hp
      exact (xs_grp hx1 hpr hla t).2 p hp
    have hnwd : ∀ t, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t) := fun t => by
      rw [(hdst t).1, (hdst t).2.1]
      exact (xs_grp hx1 hpr hla t).1
    /- the job's view and its invariant -/
    let y := jobY (g 24) (g 1407) T
    have hwords : ∀ w ∈ y.words, WordAt st1.data.dmem w.1 8 w.2 := by
      obtain ⟨hw', -⟩ := c967_view hA
      intro w hwm
      have h := hw' w (by rw [eb]; exact hwm)
      refine WordAt.of_agree h fun i hi => hso1 _ fun hx' => ?_
      obtain ⟨o, ho1, ho2, e⟩ := jobY_word_off _ _ _ hwm hi
      have := (hret _ hx').1
      rw [e, off_toNat hl3 ho2] at this
      omega
    have hro0 : RodataIn st.data.dmem := E.rodataIn hpre hS c967_plain.std hA fun x hx' hr' => by
      rw [c967_plain.dirty] at hx'
      rw [c967_plain.task_eq hx', hA.p.2.inTask.2] at hr'
      exact rodata_task hpre hr'
    have hro : RodataIn st1.data.dmem := fun t ht => by
      obtain ⟨hby, hnw, hal⟩ := hro0 t ht
      exact ⟨ProverAsm.Transcript.X64Tier.BytesAt.keep hby hso1 fun i hi hx' =>
        (E.rodata_not hpre ⟨_, List.mem_map_of_mem ht, inRange_add_self hi⟩).1 (hret _ hx').2, hnw, hal⟩
    have hlocSl : ∀ p, InRange (g 24) 3072 p → ¬y.Slots p := fun p hp hs' =>
      rtMemT_not_stack hpre (hslh p hs') (loc_stack hpre hS hl hp)
    have hinv : y.Inv st1.data.dmem :=
      jobY_inv hl3 hwords hlocSl (fun i hi => by
        by_cases hT : T = 0
        · rw [hT] at hi; omega
        obtain ⟨cap, -, hm', ho⟩ := xs_slot hx1 (Nat.pos_of_ne_zero hT)
        exact (hla.2.2 _ (ho.live _ (List.mem_append_left _ hm')).1).1 i hi)
        hslot htls fun i hi => (htc _ (.inl (inRange_add_self hi))).2.2.2.2
    /- the job's bytes -/
    have hrod : ∀ p, RodataBytes p → ¬y.Slots p ∧ ¬vfoldW inputs dst p := fun p hp =>
      ⟨fun hs' => rodata_not_heap hpre hp (hslh p hs'), fun hw' => rodata_not_heap hpre hp (hheld p (hW p hw')).1⟩
    have hInv : SlotInv y (fun d ↦ VFoldEnvAt Rp inp d y.env inputs r eq dst) inp (vfoldW inputs dst) st1.data.dmem := by
      refine ⟨hinv, hro, henv, fun p hp => ?_, fun p hp => (hheld p (hW p hp)).2.2.1, fun p hp => ?_⟩
      · rcases hp with hp | hp
        · obtain ⟨-, hnw', hloc | hro' | hh⟩ := hinp p hp
          · exact ⟨hlocSl p hloc, hnw'⟩
          · exact hrod p hro'
          · exact ⟨(hheld p hh).2.2.1, hnw'⟩
        · exact hrod p hp
      · rcases hp with hp | hp
        · exact (hinp p hp).1
        · exact (hheld p (hW p hp)).2.2.2.2
    have hpos : 0 < (vfoldTasks (vNOut inputs)).length := by rw [← hn]; exact pos_of_ne hn0
    have hj := hjob y 0 inputs r eq dst inp rfl rfl hnwd (fun t => (hdst t).2.2.1) (fun t => (hdst t).2.2.2.1)
      (fun t => (hdst t).2.2.2.2)
    have hsp := slot_inline hj hpos (w0 := w0) hw0 (σ := σ) (tbs := sc.tbs) (lines := L)
    refine ⟨_, _, hsp, ?_, ?_⟩
    swap
    · rintro st2 ⟨σ', L', ⟨⟨d', rfl, hso'⟩, hsv, hdf⟩, hstep⟩
      refine ⟨σ', L', fun p => y.Slots p ∨ vfoldW inputs dst p, hstep, hsv, fun p hp => ?_, fun x hx' => ?_, hdf, ?_⟩
      · rw [hso' p fun h => hp (h.elim .inl fun h => .inr (.inl h.1))]
        exact vfold_eff_same enc rfl rfl (Nat.le_of_lt hslot) hnwd hw0 _ p fun h => hp (.inr (.inr h))
      · rcases hx' with hs' | hw'
        · exact ((hsl x hs').2.1.1 x hs').symm
        · exact ⟨(hheld x (hW x hw')).1, (hheld x (hW x hw')).2.1⟩
      · rw [xeAt_S0 (i := j969.i) (by decide) (by decide) (by decide)]
        have hgk : ∀ j, eKeep j = true → gC (σOf [] c967 j969 lf.S) [] [] env st2.data j = g j := fun j hj =>
          have h := glOk_call hgl hlf (List.mem_singleton_self _) hs hj
          gC_keep h.1 h.2
        exact xs_dispatch hx1 (fun j hj => gC_keep (rlKeep_lookup hkp hj) rfl)
          (fun j hj => hgk j (eKeep_gl hj)) (fun j hj => hgk j (eKeep_sl hj)) hla hpr.2.2.2 hstep
    refine ⟨⟨?_, ?_, ?_, callee_stackOk hpre hSr hl hr hk0, ?_, ?_, hcw, hInv, trivial,
      hm.df.trans hb.df⟩, RtAtM.rtAt hrt, hpr.2.2.2, ?_⟩
    · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (hregs (.rdi, .ptr 8 1680) (by simp))]
      show env.base 8 + BitVec.ofInt 64 1680 = off (g 24) 1680
      rw [eb]
      rfl
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ (hregs (.rsi, .lit 0) (by simp))]
      rfl
    · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (hregs (.rdx, BIN.v 1401) (by simp))]
      exact hn
    · rw [hr, toNat_sub_ofNat (by omega)]
      have := hl.1
      omega
    · /- the callee's stack, below the local area, misses the job's bytes -/
      intro p hp hj'
      have hlt := BL.callee_below hpre hSr hl hr hp
      have hcs := (callee_stack hpre hSr hl hr hp).1
      have hloc : ¬InRange (g 24) 3072 p := fun h => by
        rw [ProverX64V3Clmul.Runtime.inRange_iff hl3] at h
        omega
      rcases hj' with (hs' | ⟨w, hwm, hin⟩ | ht | hc') | hro' | hi' | hw'
      · exact rtMemT_not_stack hpre (hslh p hs') hcs
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
        obtain ⟨o, ho1, ho2, e⟩ := jobY_word_off _ _ _ hwm hi
        rw [e, off_toNat hl3 ho2] at hlt
        omega
      · exact (htc p (.inl ht)).2.2.2.1 hcs
      · exact (htc p (.inr hc')).2.2.2.1 hcs
      · exact (E.rodata_not hpre hro').1 hcs
      · obtain ⟨-, -, hloc' | hro' | hh⟩ := hinp p hi'
        · exact hloc hloc'
        · exact (E.rodata_not hpre hro').1 hcs
        · exact rtMemT_not_stack hpre (hheld p hh).1 hcs
      · exact rtMemT_not_stack hpre (hheld p (hW p hw')).1 hcs
    · /- the job's bytes and the callee's stack off the runtime's state -/
      rintro p ((((hs' | ⟨w, hwm, hin⟩ | ht | hc') | hro' | hi' | hw')) | hsr)
      · exact BL.offRt_live hpre hrt hpr (hsl p hs').1 (hsl p hs').2.2 hs' (hslh p hs')
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Transcript.X64Tier.InRange.exists hin
        obtain ⟨o, ho1, ho2, e⟩ := jobY_word_off _ _ _ hwm hi
        refine BL.offRt_stack hpre hrt hLi (loc_stack hpre hS hl ?_)
        rw [e, ProverX64V3Clmul.Runtime.inRange_iff hl3, off_toNat hl3 ho2]
        omega
      · exact ⟨(htc p (.inl ht)).1, (htc p (.inl ht)).2.1, (htc p (.inl ht)).2.2.1⟩
      · exact ⟨(htc p (.inr hc')).1, (htc p (.inr hc')).2.1, (htc p (.inr hc')).2.2.1⟩
      · exact BL.offRt_rodata hpre hrt hLi (rodata_got hpre) hro'
      · obtain ⟨-, -, hloc' | hro' | hh⟩ := hinp p hi'
        · exact BL.offRt_stack hpre hrt hLi (loc_stack hpre hS hl hloc')
        · exact BL.offRt_rodata hpre hrt hLi (rodata_got hpre) hro'
        · exact (hheld p hh).2.2.2.1
      · exact (hheld p (hW p hw')).2.2.2.1
      · exact BL.offRt_stack hpre hrt hLi (callee_stack hpre hSr hl hr hsr).1

end

end

end ProverAsm.Bus.X64.Products.RL.E
