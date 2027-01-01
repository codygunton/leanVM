module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Args
public import ProverAsm.Contract.Prove.ProductsImage
public import ProverAsm.Witness.BusEntry
import ProverAsm.Witness.Place.Stand
import ProverAsm.Heavy

/-!
# A state that meets `prove_products_with`'s precondition, with two threads

`products_pre_two`: `ProductsPre` holds at `mProd`, with a pool of two threads (one of them has not started) and at most
65536 bytes of stack. So its last clause, which takes what the pool's threads write off the jobs' read-only objects, is
met where the threads write something. `products_two`: there is a host with such a state.

The three trees have depth `1` and two leaves each, all `1`. The result is at `0x20001000`, the three `Leaves` at
`0x20002000`, the `ProverState` at `0x20003000`, with a sponge whose state is zero and an empty proof, and tree `t`'s
leaves at `0x20004000 + 0x100 * t`. The heap has these three blocks besides those of `sT`; they are at addresses that the
model allocator does not hand out, so the runtime is the model's with an invariant that does not read the list of the
live blocks (`rtProd`). It is no state that a run is shown to reach.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Witness.BusEntry (lvBytes leavesAt_of)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

@[expose] public section

/-- Two leaves, both `1`. -/
def leaves2 : LeafVecs := ⟨[1, 1], [], [], []⟩

/-- The buffers of one `Leaves`: the leaves at `p`, the other three empty. -/
def bufs2 (p : BitVec 64) : LeavesBufs := ⟨(p, 2), (8, 0), (8, 0), (8, 0)⟩

/-- Where tree `t`'s leaves are. -/
def leafP (t : Nat) : BitVec 64 := BitVec.ofNat 64 (0x20004000 + 0x100 * t)

/-- The heap blocks of the leaves. -/
def blkP : List (BitVec 64 × Nat) := [(0x20004000#64, 48), (0x20004100#64, 48), (0x20004200#64, 48)]

/-- The call's data: the three `Leaves`, the `ProverState`, the leaves. -/
def esP : List Ent := [
  (0x20002000#64, 96, lvBytes (bufs2 (leafP 0)) leaves2), (0x20002060#64, 96, lvBytes (bufs2 (leafP 1)) leaves2),
  (0x200020C0#64, 96, lvBytes (bufs2 (leafP 2)) leaves2), (0x20003000#64, 288, List.replicate 288 0),
  (0x20004000#64, 48, leaves2.values.flatMap E.toBytes), (0x20004100#64, 48, leaves2.values.flatMap E.toBytes),
  (0x20004200#64, 48, leaves2.values.flatMap E.toBytes)]

/-- The arguments' regions: the result, the `Leaves`, the `ProverState`, the leaves. -/
def rsP : List (BitVec 64 × Nat) := [(0x20001000#64, 96), (0x20002000#64, 288), (0x20003000#64, 288)] ++ blkP

/-- The arguments. -/
def argsP : ProductsArgs :=
  ⟨1, fun _ ↦ #[1, 1], fun _ ↦ leaves2, fun t ↦ bufs2 (leafP t.val), ⟨spongeZ, [], [], ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩⟩⟩

/-- The runtime's state: `sT` with the leaves' blocks live. -/
def sProd : RtState := { sT with live := blkP ++ sT.live }

/-- The model's runtime, its invariant at the live blocks of `sT`. -/
def rtProd : Runtime where
  budget := 64
  current := (wrt 64).current
  pre := (wrt 64).pre
  Inv σ d := (wrt 64).Inv { σ with live := sT.live } d
  inv_frame σ d d' h hs := (wrt 64).inv_frame { σ with live := sT.live } d d' h hs
  inv_rec σ d h := (wrt 64).inv_rec { σ with live := sT.live } d h
  inv_tls σ σ' d h h' := (wrt 64).inv_tls { σ with live := sT.live } { σ' with live := sT.live } d h h'

/-- **The entry.** -/
def mProd [Kraken.Labels] [End] (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20001000, rsi := 0x20002000, rdx := 0x20003000 }
  dmem := dT G C esP

/-- The read-only objects that `ProductsPre` names, as parts of the image. -/
def partsP : List (Label × Nat × Nat) :=
  tabParts productsRodata ++ (gkrVtables ++ fillEqVtables).map (fun v ↦ (v.1, 0, 48)) ++
    [(ProverAsm.Statement.Keccak.rcLabel, 0, 192)] ++ [(inTaskTlsIndexLabel, 0, 16), (workerIdTlsIndexLabel, 0, 16)]

/-- The same as regions. -/
abbrev prodRo [Kraken.Labels] : List (BitVec 64 × Nat) := partsP.map partOf

end

public section

theorem data_prod : Data esP where
  len := by
    simp only [esP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide +kernel
  lay := by
    show Commit.LayOk [(0x20002000#64, 96), (0x20002060#64, 96), (0x200020C0#64, 96), (0x20003000#64, 288),
      (0x20004000#64, 48), (0x20004100#64, 48), (0x20004200#64, 48)]
    decide
  area := by
    simp only [esP, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide

theorem prod_place : ∀ r ∈ rsP, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ 0x200F0008 ∨ 0x20100008 + 8 ≤ r.1.toNat) := by decide

theorem blk_place : ∀ b ∈ blkP, 0x20000000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x28000000 ∧ 0 < b.2 ∧ b.2 < 2 ^ 61 := by decide

theorem prod_quiet : ∀ l ∈ partsP.map (·.1), ∀ s ∈ busyStatics, s.1 ≠ l := by decide +kernel

theorem prodTables_mem : ∀ t ∈ productsRodata, t ∈ proveImageAll.tables := by decide +kernel

theorem prodSlots : ∀ v ∈ gkrVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel

theorem prod_parts : ∀ p ∈ partsP, p.1 ∈ proveLabels ∧ p.2.1 + p.2.2 ≤ 0x4000 := fun p hp => by
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        have hs : t.2.length ≤ 0x4000 := prove_fits.tables t (prodTables_mem t ht)
        exact ⟨table_label (prodTables_mem t ht), by dsimp only; omega⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
        exact ⟨slot_label (prodSlots v hv), show 0 + 48 ≤ 0x4000 by decide⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨table_label rc_table, by decide⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨tls_label oodIndex_mem.1, by decide⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨tls_label oodIndex_mem.2, by decide⟩

/-- The objects are in windows apart from each other. -/
theorem prod_nodup : (partsP.map (·.1)).Nodup := by decide +kernel

theorem leavesOf_two : LeavesOf #[1, 1] 1 leaves2 := by
  refine ⟨rfl, ⟨by decide, by decide, fun i hi ↦ ?_⟩, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
    List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  have : i < 2 := hi
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rfl
  · rfl

section
variable [Kraken.Labels] {G C : Label → Nat} {S : Nat}

theorem ro_image : tableRegions productsRodata ++ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] = prodRo := by
  unfold prodRo partsP
  rw [List.map_append, List.map_append, List.map_append, ← tab_parts, ← vt_parts]
  refine congrArg₂ _ (congrArg _ ?_) ?_
  · exact congrArg (fun x => [x]) (Prod.ext (BitVec.add_zero _).symm rfl)
  · exact congrArg₂ (fun x y => [x, y]) (Prod.ext (BitVec.add_zero _).symm rfl) (Prod.ext (BitVec.add_zero _).symm rfl)

/-- The objects are what a call may list as read-only. -/
theorem prod_still (hF : HostFacts G C) : ∀ r ∈ prodRo, Still r := fun r hr => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  obtain ⟨h1, h2⟩ := prod_parts p hp
  obtain ⟨e, h3, h4⟩ := part_at hF h1 h2
  refine ⟨by dsimp only; omega, by dsimp only; omega, fun q hq => ?_⟩
  have hw := win_of hF h1 h2 hq
  have hl := win_low hF hw
  exact ⟨hl, busy_win (prod_quiet _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) hw hl.2⟩

/-- Two of them are apart. -/
theorem prod_apart (hF : HostFacts G C) : prodRo.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  refine List.pairwise_map.mpr ((List.pairwise_map.mp prod_nodup).imp_of_mem fun {p p'} hp hp' hne => ?_)
  obtain ⟨h1, h2⟩ := prod_parts p hp
  obtain ⟨h1', h2'⟩ := prod_parts p' hp'
  obtain ⟨e, -, -⟩ := part_at hF h1 h2
  obtain ⟨e', -, -⟩ := part_at hF h1' h2'
  have := idxAddr_apart h1 h1' hne
  unfold Apart
  dsimp only
  omega

theorem prod_args (hF : HostFacts G C) : ArgRegs rsP 0x200F0008 0x20100008 := arg_regs hF prod_place (by unfold Apart; decide)

/-- **The arguments, `IN_TASK`'s byte and read-only objects, together**, as `ProductsPre` lists them. -/
theorem prod_regions {m : MachineData} (hF : HostFacts G C) (hT : ThreadFacts C) (hs : StackAt m S 0x200F0008 0x20100008)
    {ts : List (BitVec 64 × Nat)} (hts : ts.Sublist prodRo) : Regions sT m S (rsP ++ [(itT, 1)] ++ ts) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (prod_args hF).regions hF hT (fun t ht => prod_still hF t (hts.subset ht)) hs
  refine ⟨fun r hr => (List.mem_append.mp hr).elim (h1 r) (h3 r), List.pairwise_append.mpr ⟨h2, (prod_apart hF).sublist hts,
    fun r hr t ht => ?_⟩⟩
  have := h4 t ht r hr
  unfold Apart at this ⊢
  omega

variable [End]

theorem stack_prod (hS : S ≤ 65536) : StackAt (mProd G C) S 0x200F0008 0x20100008 := ⟨rfl, by omega, by decide, by decide⟩

/-- The leaves' blocks are live beside the others. -/
theorem live_prod (hF : HostFacts G C) : LiveApart sProd (dT G C esP) := by
  obtain ⟨h1, h2, h3⟩ := (rtAt hF data_prod).2.1
  have area : ∀ b ∈ blkP, ∀ q, InRange b.1 b.2 q → Area q := fun b hb q hq => by
    obtain ⟨p1, p2, -, -⟩ := blk_place b hb
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    exact ⟨by omega, by omega⟩
  refine ⟨fun b hb i hi => ?_, List.pairwise_append.mpr ⟨by unfold Apart; decide, h2, fun b hb b' hb' => ?_⟩, fun b hb => ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact free_own hF (.inl (area b hb _ (ProverAsm.Runtime.inRange_add hi)))
    · exact h1 b hb i hi
  · obtain ⟨-, hw, -, -, hp, -⟩ := h3 b' hb'
    have hq := live_at hb' (ProverAsm.Runtime.inRange_add (a := b'.1) (show b'.2 - 1 < b'.2 by omega))
    have hlt := b'.1.isLt
    unfold NoWrap at hw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hq
    have := (blk_place b hb).1
    exact .inr (by omega)
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨p1, p2, p3, p4⟩ := blk_place b hb
      have hm := dT_mapped (G := G) (C := C) data_prod (A := b.1.toNat) (n := b.2) (by omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hm
      refine ⟨hm, by unfold NoWrap; omega, fun h => ?_, p4, p3, by omega⟩
      rw [h] at p1
      exact absurd p1 (by decide)
    · exact h3 b hb

theorem rtPre_prod (hF : HostFacts G C) (hS : S ≤ 65536) : RtPre rtProd S sProd (mProd G C) := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := (stack_prod (G := G) (C := C) hS).rtPre hF data_prod rfl
  refine ⟨h1, h2, live_prod hF, h4, ⟨h5.1, fun b hb => ?_, h5.2.2⟩, h6⟩
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨p1, p2, -, -⟩ := blk_place b hb
    refine got_free hF fun q hq => ?_
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    omega
  · exact h5.2.1 b hb

theorem ready_prod (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady sProd 2 pE wE cellW (scW C) (dT G C esP) := by
  have byte : ∀ i < 2, ∀ q, TlsByte (scW C) i q → (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000098) ∨
      (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) := fun i hi q h => by
    rcases h with h | h
    · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
      rw [cell_eq hT] at h
      exact local_block hT hi scratch_mem h
    · obtain ⟨l, hl, -, h⟩ := word_local h
      exact local_block hT hi hl h
  refine ProverAsm.Runtime.PoolReady.of_agree_lines (pool_readyT hF hT data_prod) ⟨rfl, rfl⟩ (live_prod hF)
    (fun i hi q hq => dT_some data_prod ?_) (fun _ _ _ => rfl) (fun _ _ h => absurd h (Nat.lt_irrefl 0))
    (fun b hb _ => List.mem_append_right _ hb) (fun _ _ h => .inl h) (fun b hb => ?_) fun _ _ => rfl
  · have := byte i hi q (.inr hq)
    omega
  · rcases List.mem_append.mp hb with hb | hb
    · refine .inr fun i hi q hq h => ?_
      have h1 := byte i hi q hq
      obtain ⟨p1, p2, -, -⟩ := blk_place b hb
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h
      omega
    · exact .inl hb

/-- The `ProverState`: 288 zero bytes. -/
theorem ps_prod (hF : HostFacts G C) : PsPre sProd 0x20003000#64 argsP.ps (dT G C esP) := by
  have hz : HoldsAt (dT G C esP) 0x20003000#64 (List.replicate 288 0) :=
    dT_holds data_prod (0x20003000#64, 288, List.replicate 288 0) (List.mem_of_getElem? (i := 3) rfl)
  have part : ∀ {k n : Nat}, k + n ≤ 288 → HoldsAt (dT G C esP) (0x20003000#64 + BitVec.ofNat 64 k) (List.replicate n 0) := fun {k n} h i hi => by
    have hi' : i < n := by rwa [List.length_replicate] at hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hz (k + i) (by rw [List.length_replicate]; omega), List.getElem_replicate,
      List.getElem_replicate]
  have word : ∀ {k : Nat}, k + 8 ≤ 288 → ProverAsm.Runtime.WordAt (dT G C esP) (0x20003000#64 + BitVec.ofNat 64 k) 8 0 := fun {k} h =>
    ProverAsm.Witness.TranscriptTier.wordAt8 (w := 0) (by
      rw [show LeanVM.Protocol.KeccakHash.wordBytes 0 = List.replicate 8 0 by decide +kernel]
      exact part h)
  have add : ∀ k j, 0x20003000#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j = 0x20003000#64 + BitVec.ofNat 64 (k + j) := fun k j => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨⟨_, state_zero, ?_⟩, ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, ?_⟩, ⟨?_, ?_, ?_, Nat.le_refl _⟩, ?_, rfl, ?_, ?_⟩, rfl,
    ((file_at hF data_prod).table _ rc_table).1⟩
  · have := part (k := 0) (n := 240) (by decide)
    rwa [BitVec.add_zero] at this
  · exact word (k := 240) (by decide)
  · rw [add 240 8]
    exact word (k := 248) (by decide)
  · rw [add 240 16]
    exact word (k := 256) (by decide)
  · exact fun b hb => absurd hb List.not_mem_nil
  · exact fun i hi => absurd hi (Nat.not_lt_zero i)
  · exact word (k := 264) (by decide)
  · rw [add 264 8]
    exact word (k := 272) (by decide)
  · rw [add 264 16]
    exact word (k := 280) (by decide)
  · exact fun b hb => absurd hb List.not_mem_nil
  · exact fun i hi => absurd hi (Nat.not_lt_zero i)
  · show ProverAsm.Statement.TranscriptTier.Disjoint [(0x20003000#64, 288)]
    refine ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    unfold NoWrap
    decide

/-- Tree `t`'s `Leaves`. -/
theorem leaves_prod (t : Fin 3) : LeavesAt (dT G C esP) (off 0x20002000#64 (leavesBytes * t.val)) (bufs2 (leafP t.val)) leaves2 := by
  have key : ∀ {a p : BitVec 64}, HoldsAt (dT G C esP) a (lvBytes (bufs2 p) leaves2) →
      HoldsAt (dT G C esP) p (leaves2.values.flatMap E.toBytes) → NoWrap p 48 → p ≠ 0 → p.toNat % 8 = 0 →
      LeavesAt (dT G C esP) a (bufs2 p) leaves2 := fun h hv hw h0 h8 => by
    have empty : Bus.EsAt (dT G C esP) 8 [] := ⟨by unfold NoWrap; decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have no : Witness.BusEntry.HdrOk 0 8#64 0 := by decide
    exact leavesAt_of h ⟨Nat.le_refl 2, show 2 < 2 ^ 63 by decide, h0, h8⟩ no no no ⟨hw, hv⟩ empty empty
      ⟨show (8#64).toNat + 16 * 0 ≤ 2 ^ 64 by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨t, ht⟩ := t
  obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  · exact key (p := leafP 0) (dT_holds data_prod _ (List.mem_of_getElem? (i := 0) rfl)) (dT_holds data_prod _ (List.mem_of_getElem? (i := 4) rfl))
      (by unfold NoWrap; decide) (by decide) (by decide)
  · exact key (p := leafP 1) (dT_holds data_prod _ (List.mem_of_getElem? (i := 1) rfl)) (dT_holds data_prod _ (List.mem_of_getElem? (i := 5) rfl))
      (by unfold NoWrap; decide) (by decide) (by decide)
  · exact key (p := leafP 2) (dT_holds data_prod _ (List.mem_of_getElem? (i := 2) rfl)) (dT_holds data_prod _ (List.mem_of_getElem? (i := 6) rfl))
      (by unfold NoWrap; decide) (by decide) (by decide)

/-- **`prove_products_with`'s precondition holds at `mProd`**, with two threads and `S` bytes of stack. -/
theorem products_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    ProductsPre rtProd S sProd 2 pE wE cellW (scW C) argsP (mProd G C) := by
  have hD := data_prod
  have hs : StackAt (mProd G C) S 0x200F0008 0x20100008 := stack_prod hS
  have hx := index_args (G := G) hF hT hD
  have hst := prod_still hF
  have hreg : argsP.regions (mProd G C) = rsP := rfl
  have rTab : ∀ r ∈ tableRegions productsRodata, r ∈ prodRo := fun r h => by
    rw [← ro_image]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have rVt : ∀ r ∈ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)), r ∈ prodRo := fun r h => by
    rw [← ro_image]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have rRc : ∀ r ∈ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)], r ∈ prodRo := fun r h => by
    rw [← ro_image]
    exact List.mem_append_left _ (List.mem_append_right _ h)
  have rIt : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel], r ∈ prodRo := fun r h => by
    rw [← ro_image]
    exact List.mem_append_right _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp h)))
  have rWi : ∀ r ∈ tlsIndexRegions [addrOf workerIdTlsIndexLabel], r ∈ prodRo := fun r h => by
    rw [← ro_image]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  have rJobs : ∀ r ∈ tlsIndexRegions [addrOf workerIdTlsIndexLabel] ++
      vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)), r ∈ prodRo := fun r h => (List.mem_append.mp h).elim (rWi r) (rVt r)
  have rRo : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
      tableRegions productsRodata, r ∈ prodRo := fun r h =>
    (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (rIt r) (rRc r)) (rTab r)
  have kinds : ∀ {ts : List (BitVec 64 × Nat)}, ∀ r ∈ rsP ++ [(itT, 1)] ++ ts, (∀ q, InRange r.1 r.2 q → Calm q) ∨ r = (itT, 1) ∨ r ∈ ts :=
    fun r h => by
      rcases List.mem_append.mp h with h | h
      · exact (List.mem_append.mp h).imp ((prod_args hF).calm r) fun h => .inl (List.mem_singleton.mp h)
      · exact .inr (.inr h)
  have hro := (prod_args hF).regions hF hT (ts := tlsIndexRegions [addrOf workerIdTlsIndexLabel] ++
    vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))) (fun t ht => hst t (rJobs t ht)) hs
  have hsub : (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]).Pairwise
      fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    have h := prod_apart (G := G) (C := C) hF
    rw [← ro_image] at h
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.mp hr
    have := (List.pairwise_append.mp h).2.2 (TranscriptTier.rcAddr, TranscriptTier.rcSize) (List.mem_append_right _ List.mem_cons_self)
      (addrOf inTaskTlsIndexLabel, 16) List.mem_cons_self
    exact Or.symm this
  have hrs : Regions sT (mProd G C) S (rsP ++ [(itT, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (prod_args hF).regions hF hT (ts := tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]) (fun t ht => hst t (rRo t (List.mem_append_left _ ht))) hs
    rw [List.append_assoc]
    exact ⟨fun r hr => (List.mem_append.mp hr).elim (h1 r) (h3 r), List.pairwise_append.mpr ⟨h2, hsub, fun r hr t ht =>
      Or.symm (h4 t ht r hr)⟩⟩
  have hshared : SharedApart sT S pE wE 2 cellW (scW C) (rsP ++ [(itT, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tableRegions productsRodata) (mProd G C)
      (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ tableRegions productsRodata) :=
    args_shared hF hT hD rfl (fun r h => by
      rw [List.append_assoc, List.append_assoc, ← List.append_assoc (tlsIndexRegions _)] at h
      exact kinds r h) (fun t ht => hst t (rRo t ht)) hs
  unfold ProductsPre
  dsimp only
  rw [hreg]
  refine ⟨rfl, show (0x20100008#64).toNat % 16 = 8 by decide, rtPre_prod hF hS, ready_prod hF hT,
    dT_mapped (A := 0x20001000) hD (by decide), fun t => ⟨leaves_prod t, leavesOf_two⟩,
    fun b hb => List.mem_append_left _ hb, by decide, ps_prod hF, ⟨hs.tables hF hD rfl prodTables_mem, fun q ⟨r, hr, hq⟩ ⟨r', hr', hq'⟩ => ?_⟩,
    fun v hv => vtables_at hF hD prodSlots hv,
    args_panic hF hT hD rfl (ts := []) (fun r h => .inl ((prod_args hF).calm r h)) (fun _ h => absurd h List.not_mem_nil) hs,
    args_rodata hF hD rfl hst fun r h => ?_, hrs, args_scratch hT hst fun r h => ?_, fun r hr => ?_, hshared,
    hx.1.1, hx.1.2, hx.2, index_at hF hD oodIndex_mem.2, args_rodata hF hD rfl hst fun r h => .inl (rJobs r h), hro,
    args_scratch hT hst fun r h => .inr (.inr (rJobs r h)), fun q hq ⟨r, hr, hin⟩ => ?_⟩
  · have h1 := ((hst r (rTab r hr)).2.2 q hq).1
    have h2 := ((prod_args hF).calm r' hr' q hq').2.2.1
    omega
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (rTab r h)
      · exact (List.mem_cons.mp h).elim .inr fun h => .inl (rRc r h)
    · exact .inl (rIt r h)
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact (List.mem_append.mp h).imp ((prod_args hF).calm r) fun h => .inl (List.mem_singleton.mp h)
      · exact .inr (.inr (rIt r h))
    · exact .inr (.inr (rRc r h))
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi : i < 2 := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · have h := local_block hT hi scratch_mem (q := tbE i + addrOf scratchDtpoffLabel) (by
        unfold InRange
        rw [BitVec.sub_self]
        decide)
      rw [← cell_eq hT] at h
      have h : (0x30000000 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x30000098) ∨
        (0x10000390 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x10000428) := h
      have hc : scratchCellBytes = 40 := rfl
      exact hs.off (by unfold NoWrap; dsimp only; omega) (by dsimp only; omega)
    · obtain rfl := List.mem_singleton.mp hr
      have hl : lineBlock ((scW C).lines i) = (0x40#64, 0) := rfl
      rw [hl]
      exact hs.off (by unfold NoWrap; decide) (.inl (by decide))
  · exact ((hst r (rJobs r hr)).2.2 q hin).2 (worker_busy hF hT hD hq)

end

/-- **There is such a state**: on the host `hostS` (`Place/Stand.lean`) the facts that `products_pre_two` takes hold. -/
theorem products_two : ∃ (_ : Kraken.Labels) (_ : End) (G C : Label → Nat), ∀ S ≤ 65536,
    ProductsPre rtProd S sProd 2 pE wE cellW (scW C) argsP (mProd G C) := by
  letI : Kraken.Labels := @instLabelsOfHost ProverAsm.Witness.Place.Stand.hostS
  obtain ⟨_⟩ := end_exists
  exact ⟨inferInstance, inferInstance, _, _, fun _ hS => products_pre_two ProverAsm.Witness.Place.Stand.factsS
    ProverAsm.Witness.Place.Stand.threadsS hS⟩

end

#guard_axioms products_pre_two
#guard_axioms products_two

end ProverAsm.Witness.TwoState
