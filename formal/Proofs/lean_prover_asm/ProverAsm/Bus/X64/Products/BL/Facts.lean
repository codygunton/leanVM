module

public import ProverAsm.Bus.X64.Products.R.Facts
public import ProverAsm.Bus.X64.Products.BL.Cuts

/-!
# `gkr::prove_products_with`: what `BL`'s cuts carry

- `PB t X`: what every cut of tree `t` carries, from its head on, in `R.PR`'s terms: `E`'s exit
  (`E.PBl`) but the `Leaves` of the trees before `t`, which their `build_layers` consumed, and the
  live blocks those take (`freedB`), with those trees' layers built (`LayersAt`, the `Vec`s at
  `672 + 24 t'`, ghosts `111 + 3 t'` on, as `build_layers` leaves them: `LayersOf`), the transcript
  as at the entry (`R.PsAt`), and the cut's own facts `X` at the runtime's state; `PsAt.ofPre`: the
  entry's transcript (`PsPre`) as `PsAt`; the runtime's part of it `RtB`, with `RtB.stack`;
- the levels' loop: `Built` (the layers up to a level in `layers`' block), `XL` (at `c641`), `XN`
  (from `next`'s `malloc` on: the current level, `next`'s block `NextBlk`);
- `LvG t`: from `c339` on, ghosts 90 to 100 are tree `t`'s `Leaves`' words; `LvG.cap4`: the
  `fours`' capacity (ghost 93) is below `2^63`, so `stop536` refutes directive 536;
- `capS_toNat`: `next`'s capacity, `⌈(⌊|cur| / 4⌋ + tail) / 4⌉ · 4` (`and_mask`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **The entry's transcript** (`PsPre`) is `PsAt` with no bytes sent. -/
theorem PsAt.ofPre [Kraken.Labels] {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat} {sc : Scratches}
    {a : ProductsArgs} {σ : RtState} {ps : BitVec 64} {d : MachineData} (h : PsPre σ ps a.ps d.dmem) :
    R.PsAt S σ0 m0 T sc a σ ps a.ps.sponge [] d :=
  ⟨a.ps.heap.proof, by rw [List.append_nil]; exact h.1, .inl rfl, h.2.2⟩

/-- **The runtime's facts at a cut of `BL` for tree `t`**, the runtime at `σ`: `RtAtM`, the live
blocks kept but those the call may take (`R.PR`'s), the pool ready with the scratches' lines now
(`PoolNow`), the three clones done, the `Leaves` of the trees after `t` as at the entry and none of
their bytes the runtime's (a `free` of tree `t`'s `fours` or `sixteens` gives it only those), the
transcript as at the entry (`R.PsAt`), the layers of the trees before `t` (ghosts `111 + 3 t'` on:
cap, pointer, length) stored as `build_layers` leaves them (`LayersOf`). -/
structure RtB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (t : Nat) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d
  live : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live
  pool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d.dmem
  clones : ∀ t' : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t')) (a.leaves t').ones
  leaves : ∀ t' : Fin 3, t < t'.val →
    LeavesAt d.dmem (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t') (a.leaves t')
  own : ∀ t' : Fin 3, t < t'.val → ∀ x,
    InRegions (leavesFoot (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t') (a.leaves t')) x → ¬σ.own x
  ps : R.PsAt S σ0 m0 T sc a σ (reg m0 .rdx) a.ps.sponge [] d
  layers : ∀ t' : Fin 3, t'.val < t →
    ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (111 + 3 * t'.val)) (g (112 + 3 * t'.val)) (g (113 + 3 * t'.val))
      ls ∧ LayersOf a.D (a.P t') ls

/-- **At a cut of `BL` for tree `t`**, its own facts `X` at the runtime's state: `Base`, the
`Leaves`' ghosts, `D` below `64`, `IN_TASK`'s address (ghost `taskG`, its byte the cut's region 24),
and at some runtime state `σ` the runtime's facts (`RtB`) and `X σ`. -/
structure PB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (t : Nat)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  task : g taskG = sc.tbs 0 + dtpoff
  rt : ∃ σ, RtB rt S σ0 m0 T pool wp cell sc a t σ g d ∧ X σ g d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`RtB` across writes to the stack**, under ghosts `g'` that keep the clones' and the earlier
trees' layers'. -/
theorem RtB.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat} {σ : RtState}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : RtB rt S σ0 m0 T pool wp cell sc a t σ g d)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x) : RtB rt S σ0 m0 T pool wp cell sc a t σ g' d' := by
  have hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬W y := fun y hy hr => rtMem_not_stack hpre hy (hR y hr)
  have hA : ∀ y, InRegions (a.regions m0) y → ¬W y := fun y hy hr => regions_not_stack hpre hy (hR y hr)
  have hrt' := rtAtM_stack hpre h.rt hs hk hR
  refine ⟨hrt', h.live, Products.PoolNow.stack hpre h.pool hk hs hR, fun t' => ?_,
    fun t' ht' => LeavesAt.keep (h.leaves t' ht') hs fun x hx _ hr => hA x (leaves_foot hpre t' hx) hr,
    h.own, R.PsAt.stack hpre h.ps hs hk hR, fun t' ht' => ?_⟩
  · rw [hg _ (.inl ⟨t', rfl⟩)]
    exact (h.clones t').keep hk hs (fun x hx _ _ hr => new_not_stack hpre hx (hR x hr)) (fun _ h => h)
      hrt'.2.1.1.1
  · have ht := t'.isLt
    rw [hg (111 + 3 * t'.val) (.inr ⟨by omega, by omega⟩), hg (112 + 3 * t'.val) (.inr ⟨by omega, by omega⟩),
      hg (113 + 3 * t'.val) (.inr ⟨by omega, by omega⟩)]
    obtain ⟨ls, hl, hlo⟩ := h.layers t' ht'
    exact ⟨ls, R.LayersAt.keep hl hs hk hN (fun y hy => hA y (freed_regions hy)), hlo⟩

/-- **`PB` across writes to the stack**, under ghosts `g'` that keep `PB`'s (`D`, `IN_TASK`'s
address, the clones', `OnesG`'s, the earlier trees' layers'), the cut's facts `X` made `X'` by `hX`:
`Base` given. -/
theorem PB.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a t X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x) (hX : ∀ σ, X σ g d → X' σ g' d') :
    PB rt S σ0 m0 T pool wp cell dtpoff sc a t X' g' d' := by
  obtain ⟨σ, hB, hx⟩ := h.rt
  have ho := h.ones
  refine ⟨hb, ⟨fun t' => ?_, ?_⟩, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64,
    by rw [hg taskG (.inr (.inl rfl))]; exact h.task, σ,
    hB.stack hpre (fun j hj => hg j (.inr (.inr (hj.imp_right .inr)))) hs hk hR, hX σ hx⟩
  · have ht := t'.isLt
    rw [hg (420 + t'.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (424 + t'.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    exact ho.1 t'
  · rw [hg 423 (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    exact ho.2

/-- **`R`'s entry from tree 2's**: `PB 2` with tree 2's layers (cap, pointer, length `c`, `p`, `n`)
among the cut's facts is `R.PRt` under ghosts `g'` that keep `PB`'s and put the three trees' layers
at `120 + 3 t` (trees 0 and 1 from `111 + 3 t`). -/
theorem PB.toPRt {g g' : Nat → BitVec 64} {d : MachineData} {c p n : BitVec 64}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a 2
      (fun σ _ d => ∃ ls, LayersAt σ0 m0 T sc.lines a σ d c p n ls ∧ LayersOf a.D (a.P 2) ls) g d)
    (hb : Base m0 g' d) (hg : ∀ j, (j = 26 ∨ j = taskG ∨ ∃ t, j = E.blkG t) → g' j = g j)
    (hl : ∀ j, 120 ≤ j → j < 126 → g' j = g (j - 9)) (hc : g' 126 = c) (hp : g' 127 = p) (hn : g' 128 = n) :
    R.PRt rt S σ0 m0 T pool wp cell dtpoff sc a g' d := by
  obtain ⟨σ, hB, hx⟩ := h.rt
  have hly := hB.layers
  refine ⟨hb, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [hg taskG (.inr (.inl rfl))]; exact h.task,
    R.Rest.start a, σ, hB.rt, hB.live, hB.pool, fun t => by rw [hg _ (.inr (.inr ⟨t, rfl⟩))]; exact hB.clones t,
    hB.ps, fun t => ?_⟩
  match t with
  | ⟨0, _⟩ =>
    show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 120) (g' 121) (g' 122) ls ∧ _
    rw [hl 120 (by omega) (by omega), hl 121 (by omega) (by omega), hl 122 (by omega) (by omega)]
    exact hly 0 (by decide)
  | ⟨1, _⟩ =>
    show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 123) (g' 124) (g' 125) ls ∧ _
    rw [hl 123 (by omega) (by omega), hl 124 (by omega) (by omega), hl 125 (by omega) (by omega)]
    exact hly 1 (by decide)
  | ⟨2, _⟩ =>
    show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 126) (g' 127) (g' 128) ls ∧ _
    rw [hc, hp, hn]
    exact hx

end

/-! ## The levels' loop -/

/-- **A tree's layers up to `level`** in `layers`' block at `p` (`D + 1` headers of 24 bytes): the
block live and handed out during the call (`NewBlkM`); header `j` a layer (`LayerAt`) holding `l`,
which for an even `j ≤ level` stores the product tree's level `j` (`StoresLevel`), and else is
empty, its capacity `0` (`build_layers`' `Vec::new()`, which its `free` skips). -/
def Built (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (σ : RtState) (d : MachineData) (P : Array LeanVM.Parameters.E) (D level : Nat)
    (p : BitVec 64) : Prop :=
  (p, 24 * (D + 1)) ∈ σ.live ∧ NewBlkM σ0 m0 T lines (freedB a) σ d p (24 * (D + 1)) ∧
    ∀ j ≤ D, ∃ l, LayerAt σ0 m0 T lines a σ d (off p (24 * j)) l ∧
      if j ≤ level ∧ j % 2 = 0 then StoresLevel l ((LeanVM.Prover.treeLayers D P).getD j #[])
      else l = [] ∧ UsizeAt d.dmem (off p (24 * j)) 0

/-- **At the levels' loop** (`c641`, `.LBB384_79`) of tree `t`: the layers up to the level (ghost 58,
even) built in `layers`' block (ghost 44), the next level (ghost 72, the word at 224) two above it
and at most `D`. -/
structure XL (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  built : Built σ0 m0 T lines a σ d (a.P t) a.D (g 58).toNat (g 44)
  even : (g 58).toNat % 2 = 0
  next : (g 72).toNat = (g 58).toNat + 2
  le : (g 72).toNat ≤ a.D

/-- The header of `layers[level]` (ghost 44 `layers`' block, ghost 58 the level). -/
def hdrL (g : Nat → BitVec 64) : BitVec 64 := off (g 44) (24 * (g 58).toNat)

/-- **The current level** (`layers[level]`) as the loop reads it: its header's pointer and length
the ghosts 61 and 62, the tail's flag (84) whether its length is no multiple of four. The level's
entries are `Built`'s layer at the header. -/
def CurW (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  UsizeAt d.dmem (off (hdrL g) 8) (g 61).toNat ∧ UsizeAt d.dmem (off (hdrL g) 16) (g 62).toNat ∧
    (g 84).toNat = if (g 62).toNat % 4 = 0 then 0 else 1

/-- **`next`'s block** (ghost 60) for the level of length ghost 62: live and handed out during the
call, of the code's capacity `capS` (the word at 96): `⌈(⌊|cur| / 4⌋ + tail) / 4⌉ · 4` scalars. -/
def NextBlk (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  let cap := ((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4
  (g 60, 24 * cap) ∈ σ.live ∧ NewBlkM σ0 m0 T lines (freedB a) σ d (g 60) (24 * cap)

/-- **At `c670`**, after `next`'s `malloc`: the loop's facts, the current level (`CurW`), `next`'s
block null (the walk then stops at `handle_alloc_error`) or `NextBlk`. -/
def X670 (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  XL σ0 m0 T lines a t σ g d ∧ CurW g d ∧ (g 60 = 0 ∨ NextBlk σ0 m0 T lines a σ g d)

/-- **From `next`'s slot on** (`c678`): the loop's facts, the current level (`CurW`), `next`'s
block. -/
structure XN (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  loop : XL σ0 m0 T lines a t σ g d
  cur : CurW g d
  next : NextBlk σ0 m0 T lines a σ g d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- **`Built` across writes** that miss memory a call may change at the entry and the blocks it may
free (the layers' block's bytes are one or the other). -/
theorem Built.keep {σ : RtState} {d d' : MachineData} {P : Array LeanVM.Parameters.E} {D level : Nat}
    {p : BitVec 64} (h : Built σ0 m0 T sc.lines a σ d P D level p) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem) (hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬W y)
    (hA : ∀ y, InRegions (freedB a) y → ¬W y) : Built σ0 m0 T sc.lines a σ d' P D level p := by
  obtain ⟨hlv, hnew, hj⟩ := h
  refine ⟨hlv, hnew.kept hk, fun j hjD => ?_⟩
  obtain ⟨l, hl, hc⟩ := hj j hjD
  have hx : ∀ i < 24, ¬W (off p (24 * j) + BitVec.ofNat 64 i) := fun i hi => by
    rw [off, addr_add]
    exact ((hnew.2.2 _ (by omega)).1).elim (hN _) (hA _)
  refine ⟨l, R.LayerAt.keep hl hs hk hN hA hx, ?_⟩
  revert hc
  split
  · exact id
  · exact fun hc => ⟨hc.1, R.UsizeAt.keep hc.2 hs fun i hi => hx i (by omega)⟩

/-- **`Built` across a runtime call** (`RtPost`) that keeps the live blocks and is given nothing,
entered at `d1` from the local area's base with the live blocks apart from the runtime's memory. -/
theorem Built.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {σ σ' : RtState} {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) {P : Array LeanVM.Parameters.E} {D level : Nat} {p : BitVec 64}
    (h : Built σ0 m0 T sc.lines a σ d1 P D level p) (hla : LiveApart σ d1.dmem)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2) (hkl : KeepsLive σ σ') :
    Built σ0 m0 T sc.lines a σ' d2 P D level p := by
  obtain ⟨hlv, hnew, hj⟩ := h
  have hla' := hpost.2.2.1
  refine ⟨hkl _ hlv, ⟨fun i hi => hpost.1.2 _ (hnew.1 i hi), hnew.2.1,
    fun i hi => ⟨(hnew.2.2 i hi).1, hla'.1 _ (hkl _ hlv) i hi⟩⟩, fun j hjD => ?_⟩
  obtain ⟨l, hlj, hc⟩ := hj j hjD
  have hx : ∀ i < 24, ¬RtFoot σ Sr d1 (off p (24 * j) + BitVec.ofNat 64 i) := fun i hi => by
    rw [off, addr_add]
    exact R.blk_not_foot hpre hSr hl hd hla hlv hnew (by omega)
  refine ⟨l, R.LayerAt.rtCall hpre hSr hl hd hlj hla hpost (fun i hi => ⟨hx i hi, id⟩)
    fun _ _ _ _ _ hlv' => ⟨hkl _ hlv', fun _ _ => id⟩, ?_⟩
  revert hc
  split
  · exact id
  · exact fun hc => ⟨hc.1, R.UsizeAt.keep hc.2 hpost.2.2.2.1 fun i hi hr => by
      rcases hr with hr | hr | hr | hr
      · exact hx i (by omega) (.inl hr)
      · exact hx i (by omega) (.inr (.inl hr))
      · exact hr
      · exact hx i (by omega) (.inr (.inr hr))⟩

/-- **`RtB` across a runtime call** (`RtPost`) that keeps the live blocks and is given nothing,
entered at `d1` from the local area's base, the runtime after it at `σ'` (`hrt'`, by
`rt_callEffM`) with the pool ready (`hpool`), under ghosts `g'` that keep the clones' and the
earlier trees' layers'. -/
theorem RtB.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {t : Nat} {σ σ' : RtState}
    {g g' : Nat → BitVec 64} {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    (h : RtB rt S σ0 m0 T pool wp cell sc a t σ g d1) (hpost : RtPost rt Sr σ σ' (fun _ => False) d1 d2)
    (hkl : KeepsLive σ σ') (hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2)
    (hpool : PoolNow σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem)
    (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (111 ≤ j ∧ j < 120)) → g' j = g j) :
    RtB rt S σ0 m0 T pool wp cell sc a t σ' g' d2 := by
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  have hla' := hpost.2.2.1
  have hso := hpost.2.2.2.1
  have hown := hpost.2.2.2.2.1
  have hla : LiveApart σ d1.dmem := h.rt.2.1.1
  have hstk : ∀ y, scratch d1 Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  /- the `Leaves`' bytes: arguments', data memory -/
  have hlvm : ∀ t' : Fin 3, ∀ x, InRegions (leavesFoot (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t')
      (a.leaves t')) x → (d1.dmem.get? x).isSome := fun t' x hx =>
    hk0 x (regionsRc_mapped hpre (let ⟨r, hr, hxr⟩ := leaves_foot hpre t' hx; ⟨r, List.mem_append_left _ hr, hxr⟩))
  refine ⟨hrt', fun b hb h1 h2 => hkl _ (h.live b hb h1 h2), hpool, fun t' => ?_, fun t' ht' => ?_,
    fun t' ht' x hx ho => ?_, R.PsAt.rtCall hpre hSr hl hd h.ps h.rt hpost hkl
      (fun _ h => h.elim), fun t' ht' => ?_⟩
  · rw [hg _ (.inl ⟨t', rfl⟩)]
    exact (h.clones t').keep hk hso (fun x hx hno hsome hr => by
      rcases hr with hr | hr | hr | hr
      · exact hno hr
      · exact new_not_stack hpre hx (hstk _ hr)
      · exact hr
      · rw [Option.isNone_iff_eq_none.mp hr] at hsome; cases hsome) hkl hla'.1
  · exact LeavesAt.keep (h.leaves t' ht') hso fun x hx hsome hr => by
      rcases hr with hr | hr | hr | hr
      · exact h.own t' ht' x hx hr
      · exact regions_not_stack hpre (leaves_foot hpre t' hx) (hstk _ hr)
      · exact hr
      · rw [Option.isNone_iff_eq_none.mp hr] at hsome; cases hsome
  · rcases hown x ho with ho | ho | ho
    · exact h.own t' ht' x hx ho
    · have := hlvm t' x hx
      rw [Option.isNone_iff_eq_none.mp ho] at this
      cases this
    · exact ho
  · have ht := t'.isLt
    rw [hg (111 + 3 * t'.val) (.inr ⟨by omega, by omega⟩), hg (112 + 3 * t'.val) (.inr ⟨by omega, by omega⟩),
      hg (113 + 3 * t'.val) (.inr ⟨by omega, by omega⟩)]
    obtain ⟨ls, hL, hof⟩ := h.layers t' ht'
    exact ⟨ls, R.LayersAt.rtCall hpre hSr hl hd hL hla hpost hkl (fun _ h => h.elim), hof⟩

end

/-- **Tree `t`'s `Leaves`' words** (`lv`): ghost `90 + i` the word at `8 i` of its 96 bytes at the
entry. -/
def LvG (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i < 11, g (90 + i) = word m0.dmem (off (reg m0 .rsi) (leavesBytes * t + 8 * i))

/-- **The `fours`' capacity** (ghost 93) is below `2^63`: a `Vec`'s. -/
theorem LvG.cap4 {m0 : MachineData} {t : Nat} {g : Nat → BitVec 64} (hlv : LvG m0 t g) {b : LeavesBufs}
    {l : LeafVecs} (hl : LeavesAt m0.dmem (off (reg m0 .rsi) (leavesBytes * t)) b l) :
    (g 93).toNat < 2 ^ 63 := by
  obtain ⟨-, ⟨⟨⟨cap, hu, -, -, -, hc, -⟩, -⟩, -⟩, -⟩ := hl
  rw [off_off] at hu
  have h3 := hlv 3 (by omega)
  rw [show 90 + 3 = 93 from rfl, show leavesBytes * t + 8 * 3 = leavesBytes * t + 24 by omega,
    word_of_usizeAt hu] at h3
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hc


/-! ## `next`'s capacity -/

/-- `y`'s bits from 2 to 58: `y` rounded down to a multiple of four, `y < 2^59`. -/
theorem and_mask (y : Nat) (h : y < 2 ^ 59) : y &&& 576460752303423484 = y / 4 * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 576460752303423484 = 2 ^ 2 * (2 ^ 57 - 1) + 0 by rfl,
    show y / 4 * 4 = 2 ^ 2 * (y / 2 ^ 2) + 0 by omega, ← Nat.div_add_mod y (2 ^ 2),
    Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)), Nat.testBit_two_pow_mul_add _ (by decide),
    Nat.testBit_two_pow_mul_add _ (by decide)]
  rw [Nat.mul_add_div (by decide), Nat.mod_div_self, Nat.add_zero]
  split
  · simp
  · rw [Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_or_ge (i - 2) 57 with h2 | h2
    · simp [h2]
    · simp [show ¬ (i - 2 < 57) by omega]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.div_lt_of_lt_mul (by omega))
        (Nat.pow_le_pow_right (by decide) h2))

/-- **`next`'s capacity** as the code computes it from a level's length `n` and the tail's flag
`ne`: `⌊n / 4⌋ + ne` rounded up to a multiple of four, for `n` below `2^60`. -/
theorem capOf_toNat [Kraken.Labels] (env : Env) (n ne : Sym) (hn : (n.eval env).toNat < 2 ^ 60)
    (hne : (ne.eval env).toNat ≤ 1) :
    ((Sym.bin .and .W64 (.bin .add .W64 (.lit 3) (.bin .add .W64 (.bin .shr .W64 n (.lit 2)) ne)) mask).eval
      env).toNat = ((n.eval env).toNat / 4 + (ne.eval env).toNat + 3) / 4 * 4 := by
  have h2 : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
  simp only [mask, Sym.eval, BinOp.apply, low_W64, ext_W64, h2, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [show ((n.eval env).ushiftRight 2).toNat = (n.eval env).toNat / 2 ^ 2 from by
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]]
  have e : (3 % 2 ^ 64 + ((n.eval env).toNat / 2 ^ 2 + (ne.eval env).toNat) % 2 ^ 64) % 2 ^ 64 =
      (n.eval env).toNat / 4 + (ne.eval env).toNat + 3 := by
    rw [Nat.mod_eq_of_lt (a := 3) (by decide), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e, Nat.mod_eq_of_lt (a := 576460752303423484) (by decide), and_mask _ (by omega)]

/-- **`next`'s capacity** (the code's `capS`, the word at 96), the level ghost 62, the tail's flag
ghost 84. -/
theorem capS_toNat [Kraken.Labels] (env : Env) (hn : (env.vars 62).toNat < 2 ^ 60) (hne : (env.vars 84).toNat ≤ 1) :
    (capS.eval env).toNat = ((env.vars 62).toNat / 4 + (env.vars 84).toNat + 3) / 4 * 4 :=
  capOf_toNat env nL neS hn hne

end

end ProverAsm.Bus.X64.Products.BL
