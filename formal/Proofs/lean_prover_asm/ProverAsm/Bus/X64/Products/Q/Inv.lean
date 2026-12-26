module

public import ProverAsm.Bus.X64.Products.Q.Facts
public import ProverAsm.Bus.X64.Products.R.Facts
public import ProverAsm.Bus.X64.Products.BL.Facts

/-!
# `gkr::prove_products_with`: what every cut of `Q` carries

`Q` runs from `qs` (the quaternary branch of the layers' loop) to `RL`'s head. Its cuts carry `PQ`:

- `R`'s facts from `rt` on (`R.PR`): `Base`, `D` (ghost 26) below `64`, `IN_TASK`'s address (ghost
  `taskG`), the transcript's run (`Rest`), the proof's block none of the call's (`ProofApart`); at the
  runtime's `σ` along the dispatches (`RtAtM`) the live blocks kept but those the call may take, the
  pool ready now (`PoolNow`), the clones of the `ones`, the `ProverState` (`PsAt`) and the three trees'
  layers (`LayersAt`, ghosts `120 + 3 t` on);
- the `Leaves`' ghosts (`OnesG`, 420 to 426), which `RL` reads;
- the layer (ghost 201), even, from `2` to `D`;
- the layers' contents below the layer but the one `QuaternaryLayerState::new` takes, and the root
  (`LayersBut`: the levels from the layer up spent by the layers before, level `layer - 2`
  any, `std::mem::take` leaves it empty);
- the live blocks off the entry's stack (`LiveOff`);
- the cut's own facts `X` at the same `σ` (from `mc` on the trees' states, `QTrees`).

`PQ.frame`: across writes to the stack and to arguments' bytes in no block the call may free;
`PQ.stack`: across writes to the stack; `PQ.rtCallF`: across a runtime call (`RtPost`) that keeps the
live blocks of `F`, among them the blocks `PQ` keeps (`QBlk`), its given bytes `G` missing the
`ProverState`, the pool's bytes and the blocks `PQ` reads (`QRd`: the entry's other live blocks need
only stay live), the blocks it hands out off the stack; `PQ.rtCall`,
`F` every block; `PQP.dispatch`: across a dispatch (`RtStep`), the blocks `PQ` reads no worker's
line, the pool after it given; `PQ.dispatch`, `PQM.dispatch`: `drain`'s or an inline run's.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open R (Rest PsAt ProofApart)

@[expose] public section

/-- **A tree's stored layers at the layer `L`**: `D + 1` of them, each even level below `L` but
`L - 2`, and the root, a stored prefix of the product tree's level (`LayersBelow L` without level
`L - 2`). -/
def LayersBut (L D : Nat) (P : Array E) (ls : List (Array E)) : Prop :=
  ls.length = D + 1 ∧ ∀ j ≤ D, j ≠ L - 2 → (j < L ∨ j = D) → (j % 2 = 0 ∨ j = D) →
    StoresLevel (ls.getD j #[]).toList ((treeLayers D P).getD j #[])

theorem LayersBelow.but {L D : Nat} {P : Array E} {ls : List (Array E)} (h : LayersBelow L D P ls) :
    LayersBut L D P ls :=
  ⟨h.1, fun j hj _ hl hk => h.2 j hj hl hk⟩

/-- **The live blocks off the entry's stack**: no byte of a block live at `σ` is in the entry's
scratch stack or its return address (`scratchRet`), so that a call's given bytes in the stack miss
them. -/
def LiveOff (m0 : MachineData) (S : Nat) (σ : RtState) : Prop :=
  ∀ b ∈ σ.live, ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)

/-- **The runtime's part of `PQ`** at its state `σ`, the pool as `Pl` states it: along the
dispatches (`RtAtM`), the live blocks kept but those the call may take, off the entry's stack
(`LiveOff`), the pool (`Pl`: ready now, `PoolNow`, or between a publication and the join,
`PoolMid`), the clones of the `ones`, the `ProverState` (`PsAt`), each tree's layers (ghosts
`120 + 3 t` on) the stored ones below the layer but level `layer - 2` (`LayersBut`), and `X`. -/
abbrev PQRtP [Kraken.Labels] (Pl : RtState → DataMem → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs) (bytes : List UInt8) (held : Sponge)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  RtAtM rt σ0 m0 T sc.lines (freedB a) σ d ∧
    (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧ LiveOff m0 S σ ∧ Pl σ d.dmem ∧
    (∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones) ∧
    PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d ∧
    (∀ t : Fin 3, ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val))
      (g (122 + 3 * t.val)) ls ∧ LayersBut (g 201).toNat a.D (a.P t) ls) ∧
    X σ g d

/-- The pool ready now (`PoolNow`), `PQ`'s pool between two dispatches. -/
abbrev PlNow [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (σ : RtState) (d : DataMem) : Prop :=
  PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d

/-- **The runtime's part of `PQ`** with the pool ready now (`PQRtP`, `PlNow`). -/
abbrev PQRt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (bytes : List UInt8) (held : Sponge)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PQRtP (PlNow σ0 m0 T pool wp cell sc a) rt S σ0 m0 T sc a bytes held X σ g d

/-- **At a cut of `Q`**, the transcript the sponge `sp` after `bytes`, `k` left of `productsA`, the
`ProverState` holding `held`, the pool as `Pl` states it: `R`'s facts (`R.PR`) but the layers'
contents and the pool, the `Leaves`' ghosts, the layer (ghost 201) even and from `2` to `D`, each
tree's layers' contents below the layer but level `layer - 2` (`LayersBut`), and `X` at the runtime's `σ`
(`PQRtP`). -/
structure PQP [Kraken.Labels] (Pl : RtState → DataMem → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState)
    (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs)
    (k : Script (List E × List E)) (sp : Sponge) (bytes : List UInt8) (held : Sponge)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  layer : 2 ≤ (g 201).toNat ∧ (g 201).toNat ≤ a.D ∧ (g 201).toNat % 2 = 0
  task : g taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel
  rest : Rest a k sp bytes
  proofApart : ProofApart m0 T sc a g d
  callApart : R.CallApart T sc a g d
  rt : ∃ σ, PQRtP Pl rt S σ0 m0 T sc a bytes held X σ g d

/-- **At a cut of `Q`** between two dispatches: `PQP` with the pool ready now (`PlNow`). -/
abbrev PQ [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (k : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (X : RtState → (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQP (PlNow σ0 m0 T pool wp cell sc a) rt S σ0 m0 T sc a k sp bytes held X g d

/-- **At a cut of `Q` between a dispatch's publication and its join**: `PQP` with the pool between
them (`PoolMid`), the `Pool` written at the offsets `Xo` since. -/
abbrev PQM [Kraken.Labels] (Xo : Nat → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs)
    (k : Script (List E × List E)) (sp : Sponge) (bytes : List UInt8) (held : Sponge)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PQP (fun σ d => PoolMid Xo σ0 m0 σ T pool wp cell sc (freedB a) d) rt S σ0 m0 T sc a k sp bytes held X g d

/-- The ghosts `PQ` reads: `D`, `IN_TASK`'s address, the clones' blocks, the layers' `Vec`s, the
layer and the `Leaves`'. -/
def PQG (j : Nat) : Prop :=
  j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129) ∨ j = 201 ∨ (420 ≤ j ∧ j < 427)

/-- **`Q`'s entry**: `R`'s facts with the layers stored below the layer (ghost 201), the `Leaves`'
ghosts, the layer even from `2` to `D`, `X` at the runtime's `σ`. -/
theorem PQ.of_PR [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {k : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData}
    (h : R.PR rt S σ0 m0 T pool wp cell sc a k sp bytes held g d (fun _ _ _ => True) (some (g 201).toNat))
    (hl : 2 ≤ (g 201).toNat ∧ (g 201).toNat ≤ a.D ∧ (g 201).toNat % 2 = 0)
    (hlo : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → LiveOff m0 S σ)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → X σ g d) :
    PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d :=
  let ⟨σ, hrt, hlive, hpool, hcl, hps, hly, _⟩ := h.rt
  ⟨h.base, h.ones, h.D, h.D64, hl, h.task, h.rest, h.proofApart, h.callApart, σ, hrt, hlive, hlo σ hrt, hpool, hcl, hps,
    fun t => let ⟨ls, hls, hof⟩ := hly t; ⟨ls, hls, LayersBelow.but hof⟩, hX σ hrt⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- `ProofApart` and `CallApart` across writes (`ProofApart.frame`, `CallApart.frame`). -/
theorem apartFrame {g g' : Nat → BitVec 64} {d d' : MachineData} (hpa : ProofApart m0 T sc a g d)
    (hca : R.CallApart T sc a g d) (hg : ∀ j, ((∃ t, j = E.blkG t) ∨ (120 ≤ j ∧ j < 129)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hhdr : ∀ i < 16, ¬W (reg m0 .rdx + BitVec.ofNat 64 (240 + i)))
    (hlay : ∀ t : Fin 3, ∀ j < (g (122 + 3 * t.val)).toNat, ∀ i < 16,
      ¬W (off (g (121 + 3 * t.val)) (24 * j) + BitVec.ofNat 64 i))
    (hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬W (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o)) :
    ProofApart m0 T sc a g' d' ∧ R.CallApart T sc a g' d' :=
  ⟨hpa.frame hg hs hhdr hlay hcell, hca.frame hg hs hlay hcell⟩

omit [Host] in
theorem onesG_keep {g g' : Nat → BitVec 64} (h : OnesG a g) (hg : ∀ j, 420 ≤ j → j < 427 → g' j = g j) :
    OnesG a g' := by
  refine ⟨fun t => ?_, by rw [hg 423 (by omega) (by omega)]; exact h.2⟩
  rw [hg (420 + t.val) (by omega) (by omega), hg (424 + t.val) (by omega) (by omega)]
  exact h.1 t

/-- **`PQP` across writes off the heap** (`hH`: no memory a call may change at the entry, no block
it may free), off the runtime's GOT slots, the workers' `SCRATCH` cells' words and the proof's
header, under ghosts `g'` that keep `PQ`'s (`PQG`): `Base`, the run, the `ProverState`, the pool
(`Pl'`) and `X` after the writes given. -/
theorem PQP.frameH {Pl Pl' : RtState → DataMem → Prop}
    {k k' : Script (List E × List E)} {sp sp' : Sponge} {bytes bytes' : List UInt8} {held held' : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PQP Pl rt S σ0 m0 T sc a k sp bytes held X g d)
    (hb : Base m0 g' d') (hg : ∀ j, PQG j → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hH : ∀ y, (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) → ¬W y)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i))
    (hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬W (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o))
    (hhdr : ∀ i < 16, ¬W (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) (hrest : Rest a k' sp' bytes')
    (hps : ∀ σ, PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d → PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held' bytes' d')
    (hPl : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' → Pl σ d.dmem → Pl' σ d'.dmem)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' → X σ g d → X' σ g' d') :
    PQP Pl' rt S σ0 m0 T sc a k' sp' bytes' held' X' g' d' := by
  have hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬W y := fun y hy => hH y (.inl hy)
  have hF : ∀ y, InRegions (freedB a) y → ¬W y := fun y hy => hH y (.inr hy)
  obtain ⟨σ, hrt, hlive, hlo, hpool, hcl, hpsAt, hly, hx⟩ := h.rt
  have hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' :=
    hrt.frame hs hk (fun x hx ho => hH x (hrt.2.2 x ho) hx) hgot
  obtain ⟨hpa, hca⟩ := apartFrame h.proofApart h.callApart
    (fun j hj => hg j (hj.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h))))) hs hhdr
    (fun t j hj i hi hr => by
      obtain ⟨ls, ⟨hl, hc, -, hnew, -⟩, -⟩ := hly t
      rw [off, addr_add] at hr
      exact (hnew.2.2 _ (by omega)).1.elim (hN _ · hr) fun h => hF _ (taken_freed h) hr) hcell
  have h201 := hg 201 (.inr (.inr (.inr (.inr (.inl rfl)))))
  refine ⟨hb, onesG_keep h.ones fun j h1 h2 => hg j (.inr (.inr (.inr (.inr (.inr ⟨h1, h2⟩))))),
    by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [h201]; exact h.layer,
    by rw [hg taskG (.inr (.inl rfl))]; exact h.task, hrest, hpa, hca, σ, hrt', hlive, hlo, hPl σ hrt' hpool,
    fun t => ?_, hps σ hpsAt, fun t => ?_, hX σ hrt' hx⟩
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    exact (hcl t).keep hk hs (fun x hx _ _ hr => hN x (hx.imp_right .inl) hr) (fun _ h => h) hrt'.2.1.1.1
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (121 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))), h201]
    obtain ⟨ls, hl, hof⟩ := hly t
    exact ⟨ls, R.LayersAt.keep hl hs hk hN hF, hof⟩

/-- **`PQ` across writes to the stack and to arguments' bytes** in no block the call may free, under
ghosts `g'` that keep `PQ`'s (`PQG`): `Base`, the run, the `ProverState` and `X` after the writes
given (`PQP.frameH`, the pool ready now by `PoolNow.write`). -/
theorem PQ.frame (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {k k' : Script (List E × List E)} {sp sp' : Sponge} {bytes bytes' : List UInt8} {held held' : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d)
    (hb : Base m0 g' d') (hg : ∀ j, PQG j → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x)
    (hhdr : ∀ i < 16, ¬W (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) (hrest : Rest a k' sp' bytes')
    (hps : ∀ σ, PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d → PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held' bytes' d')
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' → X σ g d → X' σ g' d') :
    PQ rt S σ0 m0 T pool wp cell sc a k' sp' bytes' held' X' g' d' :=
  h.frameH hb hg hs hk
    (fun y hy hr => (hR y hr).elim (rtMemT_not_stack hpre hy) fun h => hy.elim (R.regions_not_rtMem hpre h.1) h.2)
    (fun l hl i hi hr => (hR _ hr).elim
      ((pre_rt hpre).2.2.2.2.2 l hl i hi) fun h => let ⟨r, hr, hxr⟩ := h.1; (region_ok hpre hr).2 l hl i hi hxr)
    (fun i hi o _ ho hr => by
      have hf : PoolFoot T pool wp cell sc (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) :=
        .inr (.inr (.inr (.inr ⟨i, hi, .inl (inRange_add_self (Nat.lt_of_lt_of_le ho (by decide)))⟩)))
      exact (hR _ hr).elim (fun h => PoolFoot.not_stack hpre h hf) fun h => R.PoolFoot.not_regions hpre h.1 hf)
    hhdr hrest hps
    (fun _ hrt hpool => hpool.write hk hs (fun q hr hf => (hR q hr).elim
      (fun h => PoolFoot.not_stack hpre h hf) fun h => R.PoolFoot.not_regions hpre h.1 hf) hrt.2.1) hX

omit [Host] in
/-- **A pool fact kept across writes to the stack**, the runtime in place after them (`PoolNow.stack`,
`PoolMid.stack`). -/
def PlStack (m0 : MachineData) (S : Nat) (Pl : RtState → DataMem → Prop) : Prop :=
  ∀ σ (d d' : DataMem) (R : BitVec 64 → Prop), Pl σ d → Kept d d' → SameOutside d d' R →
    (∀ x, R x → scratchRet m0 S x) → LiveApart σ d' ∧ GotSlots σ d' → Pl σ d'

theorem plStack_now (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) :
    PlStack m0 S (PlNow σ0 m0 T pool wp cell sc a) := fun _ _ _ _ h hk hs => PoolNow.stack hpre h hk hs

theorem plStack_mid (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Xo : Nat → Prop} :
    PlStack m0 S (fun σ d => PoolMid Xo σ0 m0 σ T pool wp cell sc (freedB a) d) :=
  fun _ _ _ _ h hk hs => PoolMid.stack hpre h hk hs

/-- **`PQP` across writes to the stack**, the pool fact kept there (`PlStack`), under ghosts `g'`
that keep `PQ`'s: `Base` and `X` given (`PQP.frameH`). -/
theorem PQP.stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {Pl : RtState → DataMem → Prop} (hPS : PlStack m0 S Pl)
    {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PQP Pl rt S σ0 m0 T sc a k sp bytes held X g d)
    (hb : Base m0 g' d') (hg : ∀ j, PQG j → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' → X σ g d → X' σ g' d') :
    PQP Pl rt S σ0 m0 T sc a k sp bytes held X' g' d' :=
  h.frameH hb hg hs hk (fun y hy hr => rtMemT_not_stack hpre hy (hR y hr))
    (fun l hl i hi hr => (pre_rt hpre).2.2.2.2.2 l hl i hi (hR _ hr))
    (fun i hi o _ ho hr => PoolFoot.not_stack hpre (hR _ hr)
      (.inr (.inr (.inr (.inr ⟨i, hi, .inl (inRange_add_self (Nat.lt_of_lt_of_le ho (by decide)))⟩)))))
    (R.psHdr_not hpre fun x hr => .inl (hR x hr)) h.rest (fun _ hps => R.PsAt.stack hpre hps hs hk hR)
    (fun σ hrt hp => hPS σ _ _ _ hp hk hs hR hrt.2.1) hX

/-- **`PQ` across writes to the stack**, under ghosts `g'` that keep `PQ`'s: `Base` and `X` given. -/
theorem PQ.stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d)
    (hb : Base m0 g' d') (hg : ∀ j, PQG j → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x)
    (hX : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' → X σ g d → X' σ g' d') :
    PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X' g' d' :=
  PQP.stack hpre (plStack_now hpre) h hb hg hs hk hR hX

/-- **`PQP` with its pool fact weakened** at the same memory (the join: `PoolMid.join` makes the
pool between a publication and the join ready now). -/
theorem PQP.pl {Pl Pl' : RtState → DataMem → Prop} {k : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (h : PQP Pl rt S σ0 m0 T sc a k sp bytes held X g d)
    (hPl : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ d → Pl σ d.dmem → Pl' σ d.dmem) :
    PQP Pl' rt S σ0 m0 T sc a k sp bytes held X g d :=
  { h with rt := let ⟨σ, h1, h2, h3, h4, h5⟩ := h.rt; ⟨σ, h1, h2, h3, hPl σ h1 h4, h5⟩ }

/-- **The moved-out block** `mb` (level `layer - 2`'s buffer, which `std::mem::take` moves into a
`QuaternaryLayerState`): another entry of the live blocks than each block of the call's of positive
size (`CallBlk`: the layers' `Vec`s and buffers, the clones, the scratches' lines) and than the
proof's block (its header at `240(ps)`). -/
def MovedApart (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs) (g : Nat → BitVec 64)
    (d : MachineData) (mb : BitVec 64 × Nat) : Prop :=
  (∀ b, R.CallBlk T sc a g d b → 0 < b.2 → b ≠ mb) ∧
    ∀ h : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 h.cap.toNat →
      WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 h.ptr.toNat → ∀ c ∈ h.block 1, c ≠ mb

omit [Host] in
/-- **A live block of the call's misses the moved-out block** (`MovedApart`, `LiveDisjoint`). -/
theorem MovedApart.apart {g : Nat → BitVec 64} {d : MachineData} {mb : BitVec 64 × Nat}
    (h : MovedApart m0 T sc a g d mb) {σ : RtState} (hla : LiveApart σ d.dmem) (hmb : mb ∈ σ.live)
    {b : BitVec 64 × Nat} (hb : R.CallBlk T sc a g d b) (hbl : b ∈ σ.live) {y : BitVec 64}
    (hy : InRange b.1 b.2 y) : ¬InRange mb.1 mb.2 y := fun hm => by
  have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Commit.X64.Apart.symm h⟩
  have hpos : 0 < b.2 := by
    rcases Nat.eq_zero_or_pos b.2 with h0 | h0
    · unfold InRange at hy; omega
    · exact h0
  exact not_both (hla.2.2 b hbl).2.1 (hla.2.2 mb hmb).2.1
    (hla.2.1.forall hbl hmb (h.1 b hb hpos)) hy hm

omit [Host] in
/-- **The moved-out block at the take** (`std::mem::take` of tree `t`'s level `L`): `mb`, level `L`'s
block before the writes (`R.KeyBlk`), is apart after them from every block of the call's and the
proof's, the writes missing every other layer's words, the scratch cells and the proof's header, and
leaving level `L`'s capacity `0`. A block of the call's of positive size after them comes from
another key (level `L`'s is empty now), so it was that key's block before (`R.KeyBlk.frameK`),
which is not `mb` (`R.CallApart`); the proof's block was none of the call's (`ProofApart`). -/
theorem MovedApart.take {g : Nat → BitVec 64} {d d' : MachineData} (hpa : ProofApart m0 T sc a g d)
    (hca : R.CallApart T sc a g d) {t : Fin 3} {L : Nat} {mb : BitVec 64 × Nat}
    (hmb : R.KeyBlk T sc a g d (.lvl t L) mb) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hlay : ∀ (t' : Fin 3) j, (t', j) ≠ (t, L) → j < (g (122 + 3 * t'.val)).toNat → ∀ i < 16,
      ¬W (off (g (121 + 3 * t'.val)) (24 * j) + BitVec.ofNat 64 i))
    (hcell : ∀ i < T, ∀ o, 8 ≤ o → o < 24 → ¬W (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o))
    (hhdr : ∀ i < 16, ¬W (reg m0 .rdx + BitVec.ofNat 64 (240 + i)))
    (h0 : UsizeAt d'.dmem (off (g (121 + 3 * t.val)) (24 * L)) 0) : MovedApart m0 T sc a g d' mb := by
  have hs' : SameOutside d'.dmem d.dmem W := fun p hp => (hs p hp).symm
  refine ⟨fun b hb hpos e => ?_, fun h w0 w8 c hc e => ?_⟩
  · obtain ⟨k, hk⟩ := R.callBlk_iff.mp hb
    by_cases hkL : k = .lvl t L
    · subst hkL
      obtain ⟨-, cap, q, hc0, -, rfl⟩ := hk
      obtain rfl := UsizeAt.unique hc0 h0
      exact absurd hpos (by simp)
    · subst e
      exact hkL (hca k _ _ (R.KeyBlk.frameK (fun _ _ => rfl) hs (fun t' j hk' hj i hi =>
        hlay t' j (fun e => hkL (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact hk')) hj i hi)
        (fun i _ hi => hcell i hi) hk) hmb hpos)
  · subst e
    exact hpa h (ProverAsm.Transcript.X64Tier.WordAt.keep w0 hs' fun i hi => by
        rw [addr_add]; exact hhdr i (by omega))
      (ProverAsm.Transcript.X64Tier.WordAt.keep w8 hs' fun i hi => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, addr_add]; exact hhdr _ (by omega))
      c hc (R.callBlk_iff.mpr ⟨_, hmb⟩)

/-- **`PQ` across writes to the stack, to arguments' bytes in no block the call may free and to the
moved-out block** `mb` (live at `PQ`'s `σ`, memory a call may change, `MovedApart`), under ghosts
`g'` that keep `PQ`'s: `Base`, the run, the `ProverState` and `X` after the writes given. Every byte
`PQ` reads in the heap is in a block of the call's (`CallBlk`), live, another entry than `mb`. -/
theorem PQ.frameL (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    {k k' : Script (List E × List E)} {sp sp' : Sponge} {bytes bytes' : List UInt8} {held held' : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d)
    {σ : RtState} (hσ : PQRt rt S σ0 m0 T pool wp cell sc a bytes held X σ g d) {mb : BitVec 64 × Nat}
    (hmb : mb ∈ σ.live) (hheap : ∀ i < mb.2, RtMem σ0 T sc.lines m0.dmem (mb.1 + BitVec.ofNat 64 i) ∨
      InRegions (freedB a) (mb.1 + BitVec.ofNat 64 i)) (hmv : MovedApart m0 T sc a g d mb)
    (hb : Base m0 g' d') (hg : ∀ j, PQG j → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ (InRegions (a.regions m0) x ∧ ¬InRegions (freedB a) x) ∨
      InRange mb.1 mb.2 x)
    (hhdr : ∀ i < 16, ¬W (reg m0 .rdx + BitVec.ofNat 64 (240 + i))) (hrest : Rest a k' sp' bytes')
    (hps : PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held bytes d → PsAt S σ0 m0 T sc a σ (reg m0 .rdx) held' bytes' d')
    (hX : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' → X σ g d → X' σ g' d') :
    PQ rt S σ0 m0 T pool wp cell sc a k' sp' bytes' held' X' g' d' := by
  obtain ⟨hrt, hlive, hlo, hpool, hcl, hpsAt, hly, hx⟩ := hσ
  have hla : LiveApart σ d.dmem := hrt.2.1.1
  /- a byte of the moved-out block: memory a call may change, none of the runtime's -/
  have hmH : ∀ x, InRange mb.1 mb.2 x → (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧ ¬σ.own x :=
    fun x hx => by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
      exact ⟨hheap i hi, hla.1 mb hmb i hi⟩
  /- a live block of the call's: none of its bytes written but the stack's and the arguments' -/
  have hcb : ∀ b, R.CallBlk T sc a g d b → b ∈ σ.live → ∀ y, InRange b.1 b.2 y →
      (RtMem σ0 T sc.lines m0.dmem y ∨ InRegions (freedB a) y) → ¬W y := fun b hb hl y hy hH hw =>
    (hR y hw).elim (rtMemT_not_stack hpre hH) fun h => h.elim
      (fun h => hH.elim (R.regions_not_rtMem hpre h.1) h.2) (hmv.apart hla hmb hb hl hy)
  have hpool' : ∀ q, W q → ¬PoolFoot T pool wp cell sc q := fun q hr hf => by
    rcases hR q hr with h | h | h
    · exact PoolFoot.not_stack hpre h hf
    · exact R.PoolFoot.not_regions hpre h.1 hf
    · exact R.heap_not_pool hpre (hmH q h).1 hf
  have hrt' : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d' := by
    refine hrt.frame hs hk (fun x hx ho => ?_) fun l hl i hi hr => ?_
    · rcases hR x hx with h | h | h
      · exact rtMemT_not_stack hpre (hrt.2.2 x ho) h
      · exact (hrt.2.2 x ho).elim (R.regions_not_rtMem hpre h.1) h.2
      · exact (hmH x h).2 ho
    · rcases hR _ hr with h | h | h
      · exact (pre_rt hpre).2.2.2.2.2 l hl i hi h
      · obtain ⟨r, hr, hxr⟩ := h.1
        exact (region_ok hpre hr).2 l hl i hi hxr
      · exact hrt.2.1.2.2.1 mb hmb l hl i hi h
  obtain ⟨hpa, hca⟩ := apartFrame h.proofApart h.callApart
    (fun j hj => hg j (hj.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h))))) hs hhdr
    (fun t j hj i hi hr => by
      obtain ⟨ls, ⟨hl, hc, hlv, hnew, -⟩, -⟩ := hly t
      have hi' : 24 * j + i < 24 * (g (120 + 3 * t.val)).toNat := by omega
      rw [off, addr_add] at hr
      exact hcb _ (.inl ⟨t, .inl rfl⟩) hlv _ (inRange_add_self hi')
        ((hnew.2.2 _ hi').1.imp_right taken_freed) hr)
    fun i hi o _ ho hr => hpool' _ hr (.inr (.inr (.inr (.inr ⟨i, hi, .inl (inRange_add_self (Nat.lt_of_lt_of_le ho
      (by decide)))⟩))))
  have h201 := hg 201 (.inr (.inr (.inr (.inr (.inl rfl)))))
  refine ⟨hb, onesG_keep h.ones fun j h1 h2 => hg j (.inr (.inr (.inr (.inr (.inr ⟨h1, h2⟩))))),
    by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [h201]; exact h.layer,
    by rw [hg taskG (.inr (.inl rfl))]; exact h.task, hrest, hpa, hca, σ, hrt', hlive, hlo,
    hpool.write hk hs hpool' hrt'.2.1, fun t => ?_, hps hpsAt, fun t => ?_, hX hrt' hx⟩
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    refine (hcl t).keepF hk hs (fun hne hl i hi hr => ?_) (fun _ h => h) hrt'.2.1.1.1
    rcases hcl t with h0 | ⟨-, -, ⟨hmp, -, hbn⟩, -⟩
    · exact hne h0.1
    rcases hR _ hr with h | h | h
    · exact new_not_stack hpre (hbn i hi).1 h
    · exact R.regions_not_rtMem hpre h.1 ((hbn i hi).1.elim .inl fun u => .inr (.inl u))
    · exact hmv.apart hla hmb (.inl ⟨t, .inr (.inr ⟨hne, rfl⟩)⟩) hl (inRange_add_self hi) h
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (121 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))), h201]
    obtain ⟨ls, hl, hof⟩ := hly t
    exact ⟨ls, R.LayersAt.keepF hl hs hk fun b hb hlv i hi hr =>
      hcb b (.inl ⟨t, hb.imp_right .inl⟩) hlv _ (inRange_add_self hi) (R.LayersAt.blk hl hb hi).1 hr, hof⟩

/-! ## Across a runtime call -/

omit [Host] in
/-- **The blocks `PQ` reads** at `g`, `d`: a tree's layers' `Vec`'s or a layer's buffer
(`R.LayBlk`), a clone's, the `ProverState`'s (the proof's `Vec` read at `240(ps)`). A call's given
bytes must miss them. -/
abbrev QRd (m0 : MachineData) (a : ProductsArgs) (g : Nat → BitVec 64) (d : MachineData)
    (b : BitVec 64 × Nat) : Prop :=
  (∃ t : Fin 3, R.LayBlk d (g (120 + 3 * t.val)) (g (121 + 3 * t.val)) (g (122 + 3 * t.val)) b) ∨
    (∃ t : Fin 3, (a.leaves t).ones ≠ [] ∧ b = (g (E.blkG t), 16 * (a.leaves t).ones.length)) ∨
    ∃ pv : TranscriptTier.VecHdr, WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240) 8 pv.cap.toNat ∧
      WordAt d.dmem (reg m0 .rdx + BitVec.ofNat 64 240 + 8#64) 8 pv.ptr.toNat ∧
      b ∈ ({ a.ps.heap with proof := pv } : TranscriptTier.PsHeap).blocks

omit [Host] in
/-- **The blocks `PQ` keeps live** at `g`, `d`: a block live at the entry that the call may not
take, or one `PQ` reads (`QRd`). -/
def QBlk (σ0 : RtState) (m0 : MachineData) (T : Nat) (sc : Scratches) (a : ProductsArgs)
    (g : Nat → BitVec 64) (d : MachineData) (b : BitVec 64 × Nat) : Prop :=
  (b ∈ σ0.live ∧ b ∉ freedB a ∧ b ∉ sc.blocks T) ∨ QRd m0 a g d b

/-- **`PQP` across a runtime call that keeps the live blocks of `F`** entered at `d1` from the local
area's base (RSP `g 24 - 8`, `Sr` bytes of stack), to `d2` under ghosts `g'` that keep `PQ`'s: the
blocks `PQ` keeps among `F` (`hF`); the callee's contract (`hcall`), from the runtime at `σ` along
the dispatches, gives the runtime at `σ'` (`RtPost`, `RtAtM` and the pool `Pl'` after it)
keeping the live blocks of `F`, `G` missing those of them `PQ` reads (`QRd`), the blocks it hands
out off the stack, and `X'`;
`G` misses the `ProverState`'s 288 bytes, the round constants and the workers' `SCRATCH` cells (the
pool's other bytes a dispatch may write, as the pool after it is given). The runtime's state `σ` is
`PQ`'s (`hσ`). A dispatch frees the scratches' old lines, so its `F` is the blocks that are no
worker's line. -/
theorem PQP.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    {Pl Pl' : RtState → DataMem → Prop}
    (hSr : Sr + 3200 ≤ S) {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} (h : PQP Pl rt S σ0 m0 T sc a k sp bytes held X g d1)
    (hd : rspOf d1 = g 24 - 8#64) (hb : Base m0 g' d2) (hg : ∀ j, PQG j → g' j = g j) {G : BitVec 64 → Prop}
    {σ : RtState} (hσ : PQRtP Pl rt S σ0 m0 T sc a bytes held X σ g d1)
    {F : BitVec 64 × Nat → Prop} (hF : ∀ b, QBlk σ0 m0 T sc a g d1 b → F b)
    (hcall : ∃ σ', RtPost rt Sr σ σ' G d1 d2 ∧ (∀ b ∈ σ.live, F b → b ∈ σ'.live) ∧
      (∀ x, G x → ∀ b ∈ σ.live, QRd m0 a g d1 b → ¬InRange b.1 b.2 x) ∧
      (∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
      RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2 ∧ Pl' σ' d2.dmem ∧
      X' σ' g' d2)
    (hGa : ∀ x, G x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x))
    (hGc : ∀ x, G x → ∀ i < T, ¬InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes x)
    (hfc : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬RtFoot σ Sr d1 q) :
    PQP Pl' rt S σ0 m0 T sc a k sp bytes held X' g' d2 := by
  have hl := h.base.loc
  obtain ⟨hrt, hlive, hlo, -, hcl, hpsAt, hly, -⟩ := hσ
  obtain ⟨σ', hpost, hkl, hGF, hnl, hrt', hpool', hx'⟩ := hcall
  have hla := hrt.2.1.1
  have hstk : ∀ y, scratch d1 Sr y → scratchRet m0 S y := fun y hy =>
    (callee_stack hpre hSr hl hd (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _))).1
  have hR : ∀ x, (σ.own x ∨ scratch d1 Sr x ∨ G x ∨ (d1.dmem.get? x).isNone) →
      RtFoot σ Sr d1 x ∨ G x := fun x hx => by
    rcases hx with hx | hx | hx | hx
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inl hx))
    · exact .inr hx
    · exact .inl (.inr (.inr hx))
  have hvec : ∀ t : Fin 3, QRd m0 a g d1 (g (121 + 3 * t.val), 24 * (g (120 + 3 * t.val)).toNat) :=
    fun t => .inl ⟨t, .inl rfl⟩
  obtain ⟨hpa, hca⟩ := apartFrame h.proofApart h.callApart
    (fun j hj => hg j (hj.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr (.inl h)))))
    hpost.2.2.2.1
    (fun i hi hx => by
      have hxr : InRange (reg m0 .rdx) 288 (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) :=
        inRange_add_self (by omega)
      have hps : InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])
          (reg m0 .rdx + BitVec.ofNat 64 (240 + i)) := ⟨_, List.mem_append_left _ R.ps_mem, hxr⟩
      rcases hR _ hx with (hx | hx | hx) | hx
      · exact R.psRc_not_own hpre hrt (.inl hxr) hx
      · exact regionsRc_not_stack hpre hps (hstk _ hx)
      · obtain ⟨pv, hP, -, -⟩ := hpsAt
        have hm := ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hP _ (List.mem_cons_self ..) (240 + i)
          (show 240 + i < 288 by omega)
        rw [Option.isNone_iff_eq_none.mp hx] at hm
        cases hm
      · exact hGa _ hx (.inl hxr))
    (fun t j hj i hi hx => by
      obtain ⟨ls, ⟨hlen, hc, hlv, hnew, -⟩, -⟩ := hly t
      have hi' : 24 * j + i < 24 * (g (120 + 3 * t.val)).toNat := by omega
      rw [off, addr_add] at hx
      rcases hR _ hx with hx | hx
      · exact R.blk_not_foot hpre hSr hl hd hla hlv (hnew.mono fun _ => taken_freed) hi' hx
      · exact hGF _ hx _ hlv (hvec t) (inRange_add_self hi'))
    fun i hi o _ ho hx => by
      have hc : InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes
          (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o) :=
        inRange_add_self (Nat.lt_of_lt_of_le ho (by decide))
      rcases hR _ hx with hx | hx
      · exact hfc i hi _ hc hx
      · exact hGc _ hx i hi hc
  have h201 := hg 201 (.inr (.inr (.inr (.inr (.inl rfl)))))
  refine ⟨hb, onesG_keep h.ones fun j h1 h2 => hg j (.inr (.inr (.inr (.inr (.inr ⟨h1, h2⟩))))),
    by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [h201]; exact h.layer,
    by rw [hg taskG (.inr (.inl rfl))]; exact h.task, h.rest, hpa, hca, σ', hrt',
    fun b hb0 h1 h2 => hkl b (hlive b hb0 h1 h2) (hF b (.inl ⟨hb0, h1, h2⟩)),
    fun b hb => (hnl b hb).elim (hlo b) id, hpool', fun t => ?_,
    R.PsAt.rtCallF hpre hSr hl hd hpsAt hrt hpost (F := QRd m0 a g d1) (fun b hb hq => hkl b hb (hF b (.inr hq)))
      (fun pv w0 w8 b hb => .inr (.inr ⟨pv, w0, w8, hb⟩))
      (fun x hx => ⟨hGa x hx, hGF x hx⟩),
    fun t => ?_, hx'⟩
  · rw [hg _ (.inr (.inr (.inl ⟨t, rfl⟩)))]
    have hFc : (a.leaves t).ones ≠ [] → QRd m0 a g d1 (g (E.blkG t), 16 * (a.leaves t).ones.length) :=
      fun hn => .inr (.inl ⟨t, hn, rfl⟩)
    refine (hcl t).keepF hpost.1.2 hpost.2.2.2.1 (fun hn hlv i hi hx => ?_)
      (fun hn hlv => hkl _ hlv (hF _ (.inr (hFc hn)))) hpost.2.2.1.1
    rcases hcl t with h0 | ⟨-, -, ⟨hmp, -, hbn⟩, -⟩
    · exact hn h0.1
    rcases hx with hx | hx | hx | hx
    · exact hla.1 _ hlv i hi hx
    · exact new_not_stack hpre (hbn i hi).1 (hstk _ hx)
    · exact hGF _ hx _ hlv (hFc hn) (inRange_add_self hi)
    · have hm := hmp i hi
      rw [Option.isNone_iff_eq_none.mp hx] at hm
      cases hm
  · have ht := t.isLt
    rw [hg _ (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (121 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (122 + 3 * t.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))), h201]
    obtain ⟨ls, hl', hof⟩ := hly t
    exact ⟨ls, R.LayersAt.rtCallF hpre hSr hl hd hl' hla hpost (F := QRd m0 a g d1) (fun b hb => .inl ⟨t, hb⟩)
      (fun b hb hq => hkl b hb (hF b (.inr hq))) (fun x hx _ b hb hFb => hGF x hx b hb hFb), hof⟩

/-- **`PQ` across a runtime call that keeps the live blocks of `F`** (`PQP.rtCallF`): the call's
footprint misses the workers' `SCRATCH` cells by `foot_not_pool`, the pool ready now after it. -/
theorem PQ.rtCallF (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} (h : PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d1)
    (hd : rspOf d1 = g 24 - 8#64) (hb : Base m0 g' d2) (hg : ∀ j, PQG j → g' j = g j) {G : BitVec 64 → Prop}
    {σ : RtState} (hσ : PQRt rt S σ0 m0 T pool wp cell sc a bytes held X σ g d1)
    {F : BitVec 64 × Nat → Prop} (hF : ∀ b, QBlk σ0 m0 T sc a g d1 b → F b)
    (hcall : ∃ σ', RtPost rt Sr σ σ' G d1 d2 ∧ (∀ b ∈ σ.live, F b → b ∈ σ'.live) ∧
      (∀ x, G x → ∀ b ∈ σ.live, F b → ¬InRange b.1 b.2 x) ∧
      (∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
      RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2 ∧ PoolNow σ0 m0 σ' T pool wp cell sc (freedB a) d2.dmem ∧
      X' σ' g' d2)
    (hGa : ∀ x, G x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x))
    (hGc : ∀ x, G x → ∀ i < T, ¬InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes x) :
    PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X' g' d2 :=
  let ⟨σ', hpost, hkl, hGF, hrest⟩ := hcall
  PQP.rtCallF hpre hSr h hd hb hg hσ hF ⟨σ', hpost, hkl, fun x hx b hb hq => hGF x hx b hb (hF b (.inr hq)), hrest⟩
    hGa hGc fun i hi _ hc =>
    let ⟨_, hpr, _⟩ := hσ.2.2.2.1
    foot_not_pool hpre hSr h.base.loc hd hσ.1 hpr (.inr (.inr (.inr (.inr ⟨i, hi, .inl hc⟩))))

/-- **`PQ` across a runtime call that keeps the live blocks** (`PQ.rtCallF`, `F` every block), `G`
missing them; the pool ready after it by `PoolNow.rtCall`. -/
theorem PQ.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} (h : PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d1)
    (hd : rspOf d1 = g 24 - 8#64) (hb : Base m0 g' d2) (hg : ∀ j, PQG j → g' j = g j) {G : BitVec 64 → Prop}
    {σ : RtState} (hσ : PQRt rt S σ0 m0 T pool wp cell sc a bytes held X σ g d1)
    (hcall : ∃ σ', RtPost rt Sr σ σ' G d1 d2 ∧ KeepsLive σ σ' ∧ (∀ x, G x → ¬InRegions σ.live x) ∧
      (∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 i)) ∧
      RtAtM rt σ0 m0 T sc.lines (freedB a) σ' d2 ∧ X' σ' g' d2)
    (hGa : ∀ x, G x → ¬InRegions (a.regions m0 ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) x)
    (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x) :
    PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X' g' d2 :=
  let ⟨σ', hpost, hkl, hGl, hnl, hrt', hx'⟩ := hcall
  h.rtCallF hpre hSr hd hb hg hσ (F := fun _ => True) (fun _ _ => trivial)
    ⟨σ', hpost, fun b hb _ => hkl b hb, fun x hx b hb _ hin => hGl x hx ⟨b, hb, hin⟩, hnl, hrt',
      PoolNow.rtCall hpre hSr h.base.loc hd hσ.1 hσ.2.2.2.1 hpost (F := fun _ => True) (fun b hb _ => hkl b hb)
        (fun _ _ _ _ _ => trivial) hGp (fun _ _ _ => trivial) hrt', hx'⟩
    (fun x hx h => hGa x hx (h.elim (fun h => ⟨_, List.mem_append_left _ R.ps_mem, h⟩)
      fun h => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩))
    fun x hx i hi hc => hGp x hx (.inr (.inr (.inr (.inr ⟨i, hi, .inl hc⟩))))

/-- **`PQP` across a dispatch** (`RtStep` from the scratches' lines `L` (`hts`, `hLi`) to `L'`),
entered at `d1` from the local area's base with memory kept mapped since the entry: the
callee-saved registers kept, memory changed only on the callee's stack, in memory the runtime may
change and in `W`. The blocks `PQ` reads are no worker's line (`hne`), so the dispatch keeps them; it
gives the runtime the old lines, memory a call may change, and `W`, which misses the `ProverState`,
the round constants, the workers' `SCRATCH` cells and the blocks `PQ` reads (`PQP.rtCallF`); the
dispatch's footprint misses the cells (`hfc`); the pool after it given (in `hstep`), the runtime
along the dispatches by `RtStep.entry`. -/
theorem PQP.dispatch (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {Pl Pl' : RtState → DataMem → Prop} {k : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} (h : PQP Pl rt S σ0 m0 T sc a k sp bytes held X g d1)
    (hd : rspOf d1 = g 24 - 8#64) (hk0 : Kept m0.dmem d1.dmem) (hb : Base m0 g' d2)
    (hg : ∀ j, PQG j → g' j = g j) {σ : RtState} (hσ : PQRtP Pl rt S σ0 m0 T sc a bytes held X σ g d1)
    {W : BitVec 64 → Prop}
    {L : Nat → BitVec 64 × Nat} (hts : TlsScratch σ T sc.tbs sc.off L d1.dmem)
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) (hne : ∀ b, QBlk σ0 m0 T sc a g d1 b → ∀ i < T, b ≠ lineBlock (L i))
    (hstep : ∃ σ' L', RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2 ∧ Saved d1 d2 ∧
      SameOutside d1.dmem d2.dmem (fun p => scratch d1 Sr p ∨ RtMem σ T L d1.dmem p ∨ W p) ∧
      Pl' σ' d2.dmem ∧ X' σ' g' d2)
    (hWa : ∀ x, W x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x))
    (hWc : ∀ x, W x → ∀ i < T, ¬InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes x)
    (hWF : ∀ x, W x → ∀ b ∈ σ.live, QRd m0 a g d1 b → ¬InRange b.1 b.2 x)
    (hfc : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬RtFoot σ Sr d1 q) :
    PQP Pl' rt S σ0 m0 T sc a k sp bytes held X' g' d2 := by
  have hrt := hσ.1
  have hla : LiveApart σ d1.dmem := hrt.2.1.1
  obtain ⟨σ', L', hs, hsv, hso, hpl, hx'⟩ := hstep
  have hpost := RtStep.rtPost hs hsv hso
  /- the old lines' bytes: memory a call may change -/
  have hE : ∀ x, (∃ i < T, InRange (lineBlock (L i)).1 (lineBlock (L i)).2 x) →
      RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x := fun x hx =>
    RtMem.entry hrt hLi hk0 (.inr (.inr hx))
  have : Std.Symm fun b b' : BitVec 64 × Nat => Apart b.1 b.2 b'.1 b'.2 :=
    ⟨fun _ _ h => ProverAsm.Commit.X64.Apart.symm h⟩
  refine PQP.rtCallF hpre hSr h hd hb hg hσ (F := QBlk σ0 m0 T sc a g d1) (fun _ h => h)
    ⟨σ', hpost, fun b hb hF => hs.2.2.2.1 b hb (hne b hF), fun x hx b hb hF hin => ?_, fun b hb => ?_,
      (RtStep.entry hrt hLi hk0 hs).1, hpl, hx'⟩
    (fun x hx => hx.elim (fun h hp => R.psRc_not_heap hpre hp (hE x h)) (hWa x)) (fun x hx => hx.elim
      (fun h i hi hc => R.heap_not_pool hpre (hE x h) (.inr (.inr (.inr (.inr ⟨i, hi, .inl hc⟩)))))
      (hWc x)) hfc
  · rcases hx with ⟨i, hi, hx⟩ | hx
    · by_cases h0 : (L i).2 = 0
      · unfold InRange lineBlock at hx
        simp only [h0, Nat.mul_zero] at hx
        exact Nat.not_lt_zero _ hx
      · have hli := (hts i hi).2.1 (Nat.pos_of_ne_zero h0)
        exact not_both (hla.2.2 b hb).2.1 (hla.2.2 _ hli).2.1 (hla.2.1.forall hb hli (hne b (.inr hF) i hi)) hin hx
    · exact hWF x hx b hb hF hin
  · by_cases hbl : b ∈ σ.live
    · exact .inl hbl
    · exact .inr fun i hi hst => rtMemT_not_stack hpre
        (RtMem.entry hrt hLi hk0 (hs.2.2.2.2.2.1 b hb hbl _ (inRange_add_self hi))) hst

/-- **`PQ` across a dispatch** (`PQP.dispatch`, the lines `L` those `PoolNow` holds at `d1`
(`hpr`, `hLi`)): `W` misses the pool's bytes (`hWp`), the dispatch's footprint misses them by
`foot_not_pool`, the pool ready after it by `PoolNow.dispatch`. -/
theorem PQ.dispatch (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} (h : PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d1)
    (hd : rspOf d1 = g 24 - 8#64) (hk0 : Kept m0.dmem d1.dmem) (hb : Base m0 g' d2)
    (hg : ∀ j, PQG j → g' j = g j) {σ : RtState} (hσ : PQRt rt S σ0 m0 T pool wp cell sc a bytes held X σ g d1)
    {W : BitVec 64 → Prop}
    {L : Nat → BitVec 64 × Nat} (hpr : PoolReady σ T pool wp cell { sc with lines := L } d1.dmem)
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) (hne : ∀ b, QBlk σ0 m0 T sc a g d1 b → ∀ i < T, b ≠ lineBlock (L i))
    (hstep : ∃ σ' L', RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2 ∧ Saved d1 d2 ∧
      SameOutside d1.dmem d2.dmem (fun p => scratch d1 Sr p ∨ RtMem σ T L d1.dmem p ∨ W p) ∧ X' σ' g' d2)
    (hWa : ∀ x, W x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x))
    (hWp : ∀ x, W x → ¬PoolFoot T pool wp cell sc x)
    (hWF : ∀ x, W x → ∀ b ∈ σ.live, QRd m0 a g d1 b → ¬InRange b.1 b.2 x) :
    PQ rt S σ0 m0 T pool wp cell sc a k sp bytes held X' g' d2 := by
  have hl := h.base.loc
  have hrt := hσ.1
  obtain ⟨σ', L', hs, hsv, hso, hx'⟩ := hstep
  refine PQP.dispatch hpre hSr h hd hk0 hb hg hσ hpr.1.2.2.2.1 hLi hne
    ⟨σ', L', hs, hsv, hso, PoolNow.dispatch hpre hrt hk0 hpr hLi hσ.2.2.2.1.choose_spec.2.2.1
      hσ.2.2.2.1.choose_spec.2.2.2 hso (fun q hq hf => ?_) hs, hx'⟩ hWa
    (fun x h i hi hc => hWp x h (.inr (.inr (.inr (.inr ⟨i, hi, .inl hc⟩))))) hWF
    fun i hi q hc => foot_not_pool hpre hSr hl hd hrt hpr (.inr (.inr (.inr (.inr ⟨i, hi, .inl hc⟩))))
  rcases hq with hq | hq | hq
  · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inl hq))
  · exact R.heap_not_pool hpre (RtMem.entry hrt hLi hk0 hq) hf
  · exact hWp q hq hf

/-- **`PQM` across `drain`** (`PQP.dispatch`, the lines `L` those `PoolMid` holds at `d1`): `W`
touches `PoolReady`'s bytes only at the `Pool`'s offsets `Xo` (`PoolW`, `drain`'s counter), a late worker may write its
memory too (`LateW`, `Woken`), the
dispatch's footprint misses the workers' `SCRATCH` cells (`TlsScratch`, the callee's stack, data
memory), the pool between the publication and the join after it by `PoolMid.dispatch`. -/
theorem PQM.dispatch (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T)) {Xo : Nat → Prop}
    {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {d1 d2 : MachineData} (h : PQM Xo rt S σ0 m0 T pool wp cell sc a k sp bytes held X g d1)
    (hd : rspOf d1 = g 24 - 8#64) (hk0 : Kept m0.dmem d1.dmem) (hb : Base m0 g' d2)
    (hg : ∀ j, PQG j → g' j = g j) {σ : RtState}
    (hσ : PQRtP (fun σ d => PoolMid Xo σ0 m0 σ T pool wp cell sc (freedB a) d) rt S σ0 m0 T sc a bytes held X σ g d1)
    {W : BitVec 64 → Prop} {L : Nat → BitVec 64 × Nat} (hts : TlsScratch σ T sc.tbs sc.off L d1.dmem)
    (hLi : LinesIn σ0 m0 T sc (freedB a) L) (hne : ∀ b, QBlk σ0 m0 T sc a g d1 b → ∀ i < T, b ≠ lineBlock (L i))
    (hstep : ∃ σ' L', RtStep rt T sc.tbs sc.off σ L σ' L' d1 d2 ∧ Saved d1 d2 ∧
      SameOutside d1.dmem d2.dmem (fun p => scratch d1 Sr p ∨ RtMem σ T L d1.dmem p ∨ LateW σ T wp sc W p) ∧
        X' σ' g' d2)
    (hwk : Woken T wp σ.thr d1.dmem d2.dmem)
    (hWa : ∀ x, W x → ¬(InRange (reg m0 .rdx) 288 x ∨ InRange TranscriptTier.rcAddr TranscriptTier.rcSize x))
    (hWp : PoolW Xo T pool wp cell sc W)
    (hWF : ∀ x, LateW σ T wp sc W x → ∀ b ∈ σ.live, QRd m0 a g d1 b → ¬InRange b.1 b.2 x) :
    PQM Xo rt S σ0 m0 T pool wp cell sc a k sp bytes held X' g' d2 := by
  have hl := h.base.loc
  have hrt := hσ.1
  have hmid := hσ.2.2.2.1
  obtain ⟨σ', L', hs, hsv, hso, hx'⟩ := hstep
  refine PQP.dispatch hpre hSr h hd hk0 hb hg hσ hts hLi hne
    ⟨σ', L', hs, hsv, hso, PoolMid.dispatch hpre hrt hk0 hmid hLi
      (W := fun q => scratch d1 Sr q ∨ RtMem σ T L d1.dmem q ∨ W q) (hso.mono fun q hq => by
      rcases hq with hq | hq | hq | hq
      exacts [.inl (.inl hq), .inl (.inr (.inl hq)), .inl (.inr (.inr hq)), .inr hq])
      (fun q hq hf => ?pw) hwk hs, hx'⟩
    (fun x hx h => hx.elim (fun hx => hWa x hx h) fun hx =>
      (BL.wake_free hpre (late_wake hpre hmid.threads hx)).2.2.1 (h.elim
        (fun h => ⟨_, List.mem_append_left _ R.ps_mem, h⟩)
        fun h => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), h⟩))
    (fun x hx i hi hc => hx.elim (fun hx => (PoolW.agree hpre hmid.1 hpw hWp
      (d := d1.dmem) (d' := d1.dmem) fun _ _ => rfl).2.2 i hi x (.inl hc) hx) fun hx =>
        (wake_shared hpre (late_wake hpre hmid.threads hx)).2.2.2
          ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩), hc⟩)
    hWF fun i hi q hc hf => ?fc
  case fc =>
    rcases hf with ho | hst | hn
    · exact ((hts i hi).2.2.2.1 q hc).1 ho
    · exact PoolFoot.not_stack hpre (callee_stack hpre hSr hl hd
        (show scratchRet d1 Sr q from Nat.lt_of_lt_of_le hst (Nat.le_add_right _ _))).1
        (.inr (.inr (.inr (.inr ⟨i, hi, .inl hc⟩))))
    · have := (hts i hi).1.2.2.2.2.2.2.2.2.1 _ (show (q - scratchCell (sc.tbs i) sc.off).toNat < scratchCellBytes from hc)
      rw [ProverX64V3Clmul.Runtime.addr_of_sub', Option.isNone_iff_eq_none.mp hn] at this
      cases this
  case pw =>
    rcases hq with hq | hq | hq
    · exact (PoolFoot.not_stack hpre (callee_stack hpre hSr hl hd
        (show scratchRet d1 Sr q from Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _))).1 hf).elim
    · exact (R.heap_not_pool hpre (RtMem.entry hrt hLi hk0 hq) hf).elim
    · exact hWp q hq hf
end

end

end ProverAsm.Bus.X64.Products.Q
