module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafInv
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.HitModel

/-!
# `Form::add_scaled`: the climb's state

A full leaf splits into halves `l` and `r` around a key `kup` going up; each full parent does the same
one level up, until a parent has room (the climb's segment U) or the root splits (segment R). While it
climbs, `self`'s memory is no tree: the parent still has its old keys and edges. `Up` states it against
the memory `d0` before the insertion, where `World` holds with the tree `T`:

- the subtree `o` below the parents `ctx` is now `l`, `kup`, `r` (`l` at `o`'s address), their entries
  with the parents' `entryAdd T m 0` (the key `m` with `E::ZERO`), their blocks `o`'s, the new nodes
  `ys` and the clone's `xs`;
- memory changed since `d0` only in `o`'s nodes, the new nodes (`ys`, and `ws` not yet in a node), on the stack and in `self`'s length
  (still the old one: the code counts the key once the climb ends); `l` is in memory below the parents, `r` with no parent; the runtime's part of the world
  (`WorldM`) holds now;
- the key's leaf `nd` (73), the key at its index 62, is the subtree of `l` or `r` at the path `pH`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (nodeBlocks)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- **The world's runtime part**: the runtime at `σ`; the blocks `bl` replace `tf`'s among the live
blocks, each `tf`'s or handed out since the entry, pairwise apart. `World` is this with `self`'s form in
the blocks' tree (`world_m`). -/
def WorldM (σ : RtState) (bl : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  RtOk rt σ0 m0 σ d ∧ d.df = false ∧ SwapLive σ0 σ (formBlocks tf) bl ∧
    (∀ b ∈ bl, b ∈ formBlocks tf ∨ NewBlk σ0 m0 σ d b.1 b.2) ∧ bl.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2)

/-- A key going up: its buffer's words and bytes, at `d`. -/
def KeyBuf (d : DataMem) (kv : KV) : Prop :=
  kv.2.1.length ≤ kv.1.cap ∧ kv.1.cap < 2 ^ 63 ∧ kv.1.ptr ≠ 0 ∧ kv.1.ptr.toNat % 8 = 0 ∧
    ∀ i (hi : i < kv.2.1.length), UsizeAt d (off kv.1.ptr (8 * i)) kv.2.1[i]

/-- **The climb at height `hl`** below the parents `ctx`: the subtree split into `l`, `kup`, `r`; `ws` the
blocks handed out for the next split, in no node yet. -/
def Up (hl : Nat) (ctx : Path) (l : Node) (kup : KV) (r : Node) (ws : List (BitVec 64 × Nat))
    (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T σr zs d0 o xs ys σ, ∃ side : Bool, ∃ pH nd,
    Got m0 g tg t h k kb m c g' ∧
    -- before the insertion
    World rt σ0 m0 tf σr (fk f g k) (some T) zs d0 ∧ Kept m0.dmem d0.dmem ∧
    plug ctx o = T ∧ PathShape hl ctx ∧ Shape hl o ∧ UsizeAt d0.dmem (off (reg m0 .rdi) 8) (hl + ctx.length) ∧
    -- the halves
    ctxEntries ctx (l.entries ++ kup.2 :: r.entries) = entryAdd T.entries m 0 ∧
    (l.blocks ++ kup.1.block 8 ++ r.blocks).Perm (o.blocks ++ ys ++ xs) ∧ l.addr = o.addr ∧ Shape hl l ∧
    Shape hl r ∧ KeyBuf d0.dmem kup ∧
    -- memory now
    WorldM rt σ0 m0 tf σ (formBlocks (some T) ++ ys ++ xs ++ ws) d ∧ Kept d0.dmem d.dmem ∧
    SameOutside d0.dmem d.dmem (fun p => InRegions (nodeBlocks o ++ ys ++ ws) p ∨ scratchRet m0 S p ∨ LenByte m0 p) ∧
    UsizeAt d.dmem (off (reg m0 .rdi) 16) (fk f g k).terms.length ∧
    NodeAt d.dmem hl (parOf ctx) l ∧ NodeAt d.dmem hl none r ∧
    -- the key's leaf
    (if side then l else r) = plug pH nd ∧ PathShape 0 pH ∧ pH.length = hl ∧ nd.edges = [] ∧
    nd.keys.length ≤ 11 ∧ g' 73 = nd.addr ∧
    ∃ hj : (g' 62).toNat < nd.keys.length, nd.keys[(g' 62).toNat] = (⟨m.length, g' 28⟩, m, 0)

/-- The key going up in the frame: its capacity (104), pointer (105), length (106) and value (107 to 109). -/
def UpKey (kup : KV) (g' : Nat → BitVec 64) : Prop :=
  g' 104 = BitVec.ofNat 64 kup.1.cap ∧ g' 105 = kup.1.ptr ∧ g' 106 = BitVec.ofNat 64 kup.2.1.length ∧
    Limbs kup.2.2 (g' 107) (g' 108) (g' 109)

/-- `u`: the climb below a parent (100), the split child `l` (101) its edge `i` (the word at 165), the right
half (102), the height (103), the key going up. -/
def PU (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p i ctx l kup r, Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: ctx) l kup r [] g' d ∧ g' 100 = p.addr ∧
    g' 101 = l.addr ∧ g' 102 = r.addr ∧ g' 165 = off (g' 101) 536 ∧ UpKey kup g'

/-- `rp0`: the root split, the old root `l`, the right half (174), the height (170), the key going up:
its pointer (171), length (172) and capacity (173), its value (107 to 109). -/
def PR (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ l kup r, Up rt S σ0 m0 f g tf tg (g' 170).toNat [] l kup r [] g' d ∧ g' 174 = r.addr ∧
    g' 171 = kup.1.ptr ∧ g' 172 = BitVec.ofNat 64 kup.2.1.length ∧ g' 173 = BitVec.ofNat 64 kup.1.cap ∧
    Limbs kup.2.2 (g' 107) (g' 108) (g' 109)

end

/-- **A parent's block**: a subtree below a parent, put back, has the parent's 640 bytes and the
subtree's blocks among its own. -/
theorem plug_parent_perm {p : Node} {j : Nat} {cx : Path} (hok : PathOk ((p, j) :: cx)) (n : Node) :
    ∃ R, (plug ((p, j) :: cx) n).blocks.Perm ((p.addr, 640) :: (n.blocks ++ R)) := by
  obtain ⟨a, ks, es⟩ := p
  have hi : j < es.length := (hok _ List.mem_cons_self).2
  obtain ⟨R, hR⟩ := blocks_plug_perm cx fun q hq => hok q (List.mem_cons_of_mem _ hq)
  have hs : Node.size es = 640 := by
    unfold Node.size; split
    · next h => simp [h] at hi
    · rfl
  refine ⟨ks.flatMap (·.1.block 8) ++ ((es.eraseIdx j).map Node.blocks).flatten ++ R, ?_⟩
  refine (hR _).trans (((blocks_setEdge a ks es hi n).append_right R).trans ?_)
  rw [hs]
  simp only [List.append_assoc, List.cons_append]
  exact List.perm_middle

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {tf : Option Node} {σ : RtState}
  {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)} {d : MachineData}

/-- `World`'s runtime part. -/
theorem world_m (hW : World rt σ0 m0 tf σ fc n xs d) : WorldM rt σ0 m0 tf σ (formBlocks n ++ xs) d := by
  obtain ⟨h1, h2, -, -, h5, h6, h7, -⟩ := hW
  exact ⟨h1, h2, h5, h6, h7⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}
  {d d' : MachineData}

/-- **The world's runtime part across memory that changes in the world's blocks, on the stack and in
`self`'s length.** -/
theorem worldM_frame (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) (hk0 : Kept m0.dmem d.dmem)
    (hW : World rt σ0 m0 tf σ fc n xs d) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRegions (formBlocks n ++ xs) p ∨ scratchRet m0 S p ∨ LenByte m0 p) :
    WorldM rt σ0 m0 tf σ (formBlocks n ++ xs) d' := by
  have hC := ctx hpre hS
  have hself : ∀ p, InRange (reg m0 .rdi) 24 p → ¬σ.own p := fun p hp h => by
    obtain ⟨hm, ho, -⟩ := hC.xs p ⟨_, List.mem_cons_self, hp⟩
    refine (hW.1.2 p h).elim ho fun h => ?_
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  have hown : ∀ p, R p → ¬σ.own p := fun p hp => by
    rcases hR p hp with h1 | h1 | ⟨j, -, hj2, rfl⟩
    · exact (world_byte hpre hS hk0 hW (.inr h1)).2.1
    · refine fun ho => (stack_ok hC h1).2 ((hW.1.2 p ho).elim id fun h => ?_)
      have := (stack_ok hC h1).1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact hself _ (Clone.inRange_add hj2)
  have hgot : ∀ l ∈ runtimeSyms, ∀ t < 8, ¬R (gotAddr l + BitVec.ofNat 64 t) := fun l hl t ht hp => by
    rcases hR _ hp with h1 | h1 | ⟨j, -, hj2, he⟩
    · exact world_not_got hpre hW (.inr h1) hl ht rfl
    · exact hC.pre.2.2.2.2.2 l hl t ht h1
    · exact world_not_got hpre hW (.inl (he ▸ Clone.inRange_add hj2)) hl ht rfl
  obtain ⟨hrt, -, -, -, hsw, hnew, hpw, -⟩ := hW
  exact ⟨hrt.frame hs hk hown hgot, hdf, hsw, fun b hb => (hnew b hb).imp id fun h => h.kept hk, hpw⟩

/-- **A byte of the world's blocks** (`WorldM`'s): data memory, none of the runtime's, off the entry's
stack. -/
theorem worldM_byte (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) (hk0 : Kept m0.dmem d.dmem)
    {bl : List (BitVec 64 × Nat)} (hW : WorldM rt σ0 m0 tf σ bl d) {a : BitVec 64} (ha : InRegions bl a) :
    (d.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a := by
  have hC := ctx hpre hS
  obtain ⟨hrt, -, -, hnew, -⟩ := hW
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  rcases hnew b hb with hb | hb
  · obtain ⟨hm, ho, hs⟩ := hC.xs _ ⟨b, List.mem_cons_of_mem _ hb, Clone.inRange_add hi⟩
    refine ⟨hk0 _ hm, fun h => ?_, hs⟩
    rcases hrt.2 _ h with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · refine ⟨hb.1 i hi, (hb.2.2 i hi).2, fun hs => ?_⟩
    obtain ⟨hm, ho⟩ := stack_ok hC hs
    rcases (hb.2.2 i hi).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **`malloc` from the frame**, `WorldM`'s: memory kept off the runtime's and the callee's stack, so at
`self` and the world's blocks; the result null, or a new block, one more of the world's. -/
theorem worldM_malloc (hpre : AddScaledPre rt S σ0 f g tf tg m0) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    (hk0 : Kept m0.dmem d.dmem) {bl : List (BitVec 64 × Nat)} (hW : WorldM rt σ0 m0 tf σ bl d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368) {σ' : RtState} {p : BitVec 64} {sz : Nat}
    {al : BitVec 64 → Prop} (hal : Allocated rt Sr σ σ' d d' p sz al) (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (fun a => ¬(InRange (reg m0 .rdi) 24 a ∨ InRegions bl a)) ∧
      (p = 0 ∨ p ≠ 0 ∧ al p ∧ WorldM rt σ0 m0 tf σ' (bl ++ [(p, sz)]) d') := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hpost := hal.1
  have hself : ∀ a, InRange (reg m0 .rdi) 24 a → (d.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a :=
    fun a ha => by
      obtain ⟨hm, ho, hs⟩ := hC.xs a ⟨_, List.mem_cons_self, ha⟩
      refine ⟨hk0 _ hm, fun h => (hW.1.2 a h).elim ho fun h => ?_, hs⟩
      unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  refine ⟨fun a ha => hpost.2.2.2.1 a fun h => ?_, ?_⟩
  · obtain ⟨hm, ho, hsr⟩ := (not_not.mp ha).elim (hself a) (worldM_byte hpre hS hk0 hW)
    rcases h with h | h | h | h
    · exact ho h
    · exact hsr (callee_out hC hSr hd h).2.2
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases hal.2 with ⟨h0, -⟩ | ⟨hp0, hH, halign, hlive⟩
  · exact .inl h0
  have hk : Kept d.dmem d'.dmem := hpost.1.2
  obtain ⟨hrt, -, hsw, hnew, -⟩ := hW
  have hnb : NewBlk σ0 m0 σ' d' p sz := newBlk_of_handed hk0 hrt.2 hH
  have hdis := hpost.2.2.1.2.1
  unfold LiveDisjoint at hdis
  rw [hlive] at hdis
  obtain ⟨r1, h0, h1⟩ := hsw
  have hperm : ((p, sz) :: σ.live).Perm ((bl ++ [(p, sz)]) ++ r1) := by
    refine (h1.cons _).trans ?_
    simp only [List.append_assoc, List.singleton_append]
    exact List.perm_middle.symm
  refine .inr ⟨hp0, halign, ⟨⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, hdf,
    ⟨r1, h0, by rw [hlive]; exact hperm⟩, fun b hb => ?_, ?_⟩⟩
  · rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact hrt.2 a h
    · exact .inr (unm_of_kept hk0 h)
    · exact h.elim
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hnew b hb).imp id fun h => newBlk_post h hpost hk fun _ _ h => h
    · rw [List.mem_singleton.mp hb]; exact .inr hnb
  · exact ((hperm.pairwise_iff fun {_ _} h => apart_symm h).mp hdis).sublist (List.sublist_append_left _ _)

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
