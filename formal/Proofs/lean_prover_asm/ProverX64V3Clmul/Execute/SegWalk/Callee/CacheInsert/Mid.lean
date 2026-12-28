module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Env
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import ProverX64V3Clmul.Hash.TableFrame
public import ProverX64V3Clmul.Hash.Entry
public import ProverX64V3Clmul.Hash.Spec
public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverX64V3Clmul.Hash.Cap.Facts

/-!
# The cache's insert (x86-64): the runtime and the table's block along a run

`Amb`: what the call's entry `m0` gives. `Mid .. σ ctrl mask m`: `TablePost`'s facts on the runtime and the
table's block at a state `m` of the run, but for the registers and the table's bytes: the runtime at `σ`,
memory changed from `m0` only where the contract lets it, the block of the table of `mask` at `ctrl` live.

- `Mid.refl` at the entry; `Mid.write`: after writes on the scratch stack, in the header and the block.
- `Mid.rehash`: after `reserve_rehash`.
- `Mid.off`: a byte that is data memory at the entry, off the stack, the header and the old block and not
  the runtime's is off the block.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hash (blkOf BlkN blkN_of block_ne ctrlOff16)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

@[expose] public section

/-- **What the call's entry gives**: `n` bytes of stack, the old table's `ctrl0` and `mask0`. -/
structure Amb [Kraken.Labels] (rt : Runtime) (n : Nat) (σ0 : RtState) (ctrl0 : BitVec 64) (mask0 : Nat)
    (m0 : MachineData) : Prop where
  rt0 : RtPre rt n σ0 m0
  hdr : Mapped m0.dmem (reg m0 .rdi) 32
  hdrOwn : NotOwned σ0 [(reg m0 .rdi, 32)]
  got : GotApart (reg m0 .rdi) 32
  blk : BlocksLive σ0 m0.dmem (block 16 ctrl0 mask0)
  disj : Disjoint ((reg m0 .rdi, 32) :: stackRegion m0 n :: regions 16 ctrl0 mask0)

/-- **The runtime and the table's block at `m`.** -/
structure Mid [Kraken.Labels] (rt : Runtime) (n : Nat) (σ0 : RtState) (ctrl0 : BitVec 64) (mask0 : Nat)
    (m0 : MachineData) (σ : RtState) (ctrl : BitVec 64) (mask : Nat) (m : MachineData) : Prop where
  inv : rt.Inv σ m.dmem
  la : LiveApart σ m.dmem
  got : GotSlots σ m.dmem
  out : SameOutside m0.dmem m.dmem fun p ↦ σ0.own p ∨ scratch m0 n p ∨
    (InRange (reg m0 .rdi) 32 p ∨ InRegions (block 16 ctrl0 mask0) p) ∨ (m0.dmem.get? p).isNone
  own : ∀ p, σ.own p → σ0.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions (block 16 ctrl0 mask0) p
  kept : Kept m0.dmem m.dmem
  hole : HoleKept m0 m
  blk : BlocksLive σ m.dmem (block 16 ctrl mask)
  live : σ.live.Perm (block 16 ctrl mask ++ (block 16 ctrl0 mask0).foldl List.erase σ0.live)
  moved : Moved n σ0 σ m0 m (block 16 ctrl0 mask0) (block 16 ctrl mask)
  hdr : NotOwned σ [(reg m0 .rdi, 32)]
  disj : Disjoint ((reg m0 .rdi, 32) :: stackRegion m0 n :: regions 16 ctrl mask)
  thr : SameThreads σ0 σ

end

public section

/-- Three facts of three regions apart. -/
theorem disj_facts {x y : Region} {rs : List Region} (h : Disjoint (x :: y :: rs)) :
    NoWrap x.1 x.2 ∧ NoWrap y.1 y.2 ∧ (∀ r ∈ rs, NoWrap r.1 r.2) ∧ Apart x.1 x.2 y.1 y.2 ∧
      (∀ r ∈ rs, Apart x.1 x.2 r.1 r.2) ∧ ∀ r ∈ rs, Apart y.1 y.2 r.1 r.2 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := List.pairwise_cons.1 h2
  obtain ⟨h5, -⟩ := List.pairwise_cons.1 h4
  exact ⟨h1 _ (by simp), h1 _ (by simp), fun r hr ↦ h1 r (by simp [hr]), h3 _ (by simp), fun r hr ↦ h3 r (by simp [hr]),
    h5⟩

theorem block_regions {c : BitVec 64} {mask : Nat} {r : Region} (h : r ∈ block 16 c mask) : r ∈ regions 16 c mask := by
  unfold block at h
  unfold regions
  split at h
  · cases h
  · rename_i h0
    rw [ite_eq_right h0]
    unfold block
    rw [ite_eq_right h0]
    exact h

theorem regions_ne [Kraken.Labels] {c : BitVec 64} {mask : Nat} (h : mask ≠ 0) : regions 16 c mask = [blkOf 16 c mask] := by
  unfold regions
  rw [ite_eq_right h, block_ne (by decide) h]

/-- The table's block live at an entry, before and after `reserve_rehash` keeps it. -/
theorem perm_self {c : BitVec 64} {mask : Nat} {l : List Region} (h : ∀ b ∈ block 16 c mask, b ∈ l) :
    l.Perm (block 16 c mask ++ (block 16 c mask).foldl List.erase l) := by
  unfold block at h ⊢
  split
  · exact List.Perm.refl _
  · rename_i h0
    rw [ite_eq_right h0] at h
    exact List.perm_cons_erase (h _ (List.mem_singleton_self _))

variable [Host] {rt : Runtime} {n S : Nat} {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64} {mask0 mask : Nat}
  {m0 m m' : MachineData}

/-- A byte of the call's stack is data memory at the entry and none of the entry's runtime's. -/
theorem Amb.stk (A : Amb rt n σ0 ctrl0 mask0 m0) {p : BitVec 64} (h : scratchRet m0 n p) :
    (m0.dmem.get? p).isSome ∧ ¬σ0.own p ∧ ¬InRange (reg m0 .rdi) 32 p ∧ ¬InRegions (block 16 ctrl0 mask0) p := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := disj_facts A.disj
  refine ⟨?_, A.rt0.2.2.2.1 p h, fun h' ↦ not_inRange_of_apart' d1 d2 d4 h' h, fun ⟨r, hr, h'⟩ ↦
    not_inRange_of_apart' d2 (d3 r (block_regions hr)) (d6 r (block_regions hr)) h h'⟩
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off h
  exact A.rt0.1.2.2 i hi

omit [Host] in
theorem scr_ret {p : BitVec 64} (h : scratch m0 n p) : scratchRet m0 n p := by
  unfold scratch at h; unfold scratchRet
  exact Nat.lt_of_lt_of_le h (by omega)

/-- **At the entry.** -/
theorem Mid.refl (A : Amb rt n σ0 ctrl0 mask0 m0) : Mid rt n σ0 ctrl0 mask0 m0 σ0 ctrl0 mask0 m0 where
  inv := A.rt0.2.1
  la := A.rt0.2.2.1
  got := A.rt0.2.2.2.2.1
  out _ _ := rfl
  own _ h := .inl h
  kept _ h := h
  hole _ _ h := h
  blk := A.blk
  live := perm_self fun b hb ↦ (A.blk b hb).1
  moved := .inl rfl
  hdr := A.hdrOwn
  disj := A.disj
  thr := ⟨rfl, rfl⟩

/-- The block's bytes were the runtime's, unmapped or the old block's at the entry. -/
theorem Mid.src (M : Mid rt n σ0 ctrl0 mask0 m0 σ ctrl mask m) {p : BitVec 64} (h : InRegions (block 16 ctrl mask) p) :
    σ0.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions (block 16 ctrl0 mask0) p := by
  obtain ⟨b, hb, hp⟩ := h
  rcases M.moved with h | h
  · exact .inr (.inr ⟨b, h ▸ hb, hp⟩)
  · exact (handed_byte (h b hb) hp).1

/-- **Writes on the scratch stack, in the header and the block.** -/
theorem Mid.write (A : Amb rt n σ0 ctrl0 mask0 m0) (M : Mid rt n σ0 ctrl0 mask0 m0 σ ctrl mask m)
    (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → scratch m0 n p ∨ InRange (reg m0 .rdi) 32 p ∨ InRegions (block 16 ctrl mask) p) :
    Mid rt n σ0 ctrl0 mask0 m0 σ ctrl mask m' := by
  have hno : ∀ p, σ.own p → ¬W p := fun p ho hw ↦ by
    rcases hW p hw with h | h | ⟨b, hb, h⟩
    · obtain ⟨h1, h2, -, h4⟩ := A.stk (scr_ret h)
      rcases M.own p ho with h' | h' | h'
      · exact h2 h'
      · rw [Option.isNone_iff_eq_none.1 h'] at h1; cases h1
      · exact h4 h'
    · exact M.hdr p ⟨_, List.mem_singleton_self _, h⟩ ho
    · obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off h
      exact M.la.1 b (M.blk b hb).1 i hi ho
  refine ⟨rt.inv_frame σ _ _ M.inv fun a ha ↦ hs a (hno a ha), ProverX64V3Clmul.Runtime.LiveApart.of_kept M.la hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside M.got hs fun l hl i hi hw ↦ ?_, fun p hp ↦ ?_, M.own,
    fun p hp ↦ hk p (M.kept p hp), ProverX64V3Clmul.HashCap.holeKept_frame M.hole hs fun p hw ↦ ?_,
    fun b hb ↦ ⟨(M.blk b hb).1, fun i hi ↦ hk _ ((M.blk b hb).2.1 i hi), (M.blk b hb).2.2⟩, M.live, ?_, M.hdr, M.disj, M.thr⟩
  · rcases hW _ hw with h | h | ⟨b, hb, h⟩
    · exact A.rt0.2.2.2.2.2 l hl i hi (scr_ret h)
    · exact A.got l hl i hi h
    · exact M.got.2.1 b (M.blk b hb).1 l hl i hi h
  · simp only [not_or] at hp
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hp
    rw [hs p fun hw ↦ ?_]
    · exact M.out p (by simp only [not_or]; exact ⟨h1, h2, ⟨h3, h4⟩, h5⟩)
    · rcases hW p hw with h | h | h
      · exact h2 h
      · exact h3 h
      · rcases M.src h with h | h | h
        · exact h1 h
        · exact h5 h
        · exact h4 h
  · rcases hW p hw with h | h | ⟨b, hb, h⟩
    · exact .inl (A.stk (scr_ret h)).1
    · obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off h
      exact .inl (A.hdr i hi)
    · obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off h
      exact .inr ((M.blk b hb).2.1 i hi)
  · exact M.moved.imp_right fun h b hb ↦ ProverX64V3Clmul.Shim.Callees.handed_kept (h b hb) hk

/-- **After `reserve_rehash`**, entered at `m1` with `S` bytes of stack, the table grown or rehashed; the run's memory
never loses a byte (`RunCfg.Full`: a claim's). -/
theorem Mid.rehash {K V : Type} [DecidableEq K] {E : DataMem → BitVec 64 → K → V → Prop} {hash : K → Nat}
    {t : RawTable K V} {mp : K → Option V} {m1 : MachineData} {E' : RunCfg} (hF : E'.Full) (A : Amb E'.rt n σ0 ctrl0 t.mask m0)
    (M : Mid E'.rt n σ0 ctrl0 t.mask m0 σ0 ctrl0 t.mask m1) (hrdi : reg m1 .rdi = reg m0 .rdi)
    (hscr : ∀ p, scratch m1 S p → scratch m0 n p)
    (h : TablePost 16 E hash 1 E'.rt S σ0 ctrl0 t mp m1 m) (hh : HoleKept m1 m) :
    ∃ σ' ctrl', ∃ t' : RawTable K V, Mid E'.rt n σ0 ctrl0 t.mask m0 σ' ctrl' t'.mask m ∧ t'.mask ≠ 0 ∧ 1 ≤ t'.growth ∧
      RawTableAtBy 16 E m.dmem (reg m0 .rdi) ctrl' t' ∧ t'.Rep hash mp := by
  unfold TablePost at h
  simp only [hrdi] at h
  obtain ⟨-, σ', ctrl', t', hp, hown, htab, hrep, hgr, hbl, hlv, hmv, hno, hdj⟩ := h
  have hnn : ∀ p, (m1.dmem.get? p).isNone → (m0.dmem.get? p).isNone := fun p hp ↦ by
    cases hx : m0.dmem.get? p with
    | none => rfl
    | some x =>
      have := M.kept p (by rw [hx]; rfl)
      rw [Option.isNone_iff_eq_none.1 hp] at this
      cases this
  have hm : t'.mask ≠ 0 := fun h0 ↦ by have := (hrep.empty h0).2.1; omega
  have hsrc : ∀ b ∈ block 16 ctrl' t'.mask, b ∈ block 16 ctrl0 t.mask ∨
      Handed n σ0 σ' (InRegions (block 16 ctrl0 t.mask)) m0 m b.1 b.2 := fun b hb ↦ by
    rcases hmv with h | h
    · exact .inl (h ▸ hb)
    · have hd := h b hb
      refine .inr ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
      obtain ⟨h1, h2, -⟩ := hd.2.2 i hi
      have h1' : σ0.own (b.1 + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
          InRegions (block 16 ctrl0 t.mask) (b.1 + BitVec.ofNat 64 i) := h1.imp_right (Or.imp_left (hnn _))
      refine ⟨h1', h2, fun hs ↦ ?_⟩
      obtain ⟨g1, g2, -, g4⟩ := A.stk hs
      rcases h1' with h' | h' | h'
      · exact g2 h'
      · rw [Option.isNone_iff_eq_none.1 h'] at g1; cases g1
      · exact g4 h'
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := disj_facts A.disj
  obtain ⟨-, -, e3, -, e5, -⟩ := disj_facts hdj
  refine ⟨σ', ctrl', t', ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1, fun p hp' ↦ ?_, fun p ho ↦ ?_, fun p h ↦ hF.kept M.inv hp.2.1 hp.2.2.1
      (fun q ⟨b, hb, hq⟩ ↦ ⟨b, (A.blk b hb).1, hq⟩) hp.1.2 p (M.kept p h),
    fun p h1 h2 ↦ hh p h1 (M.hole p h1 h2), hbl, hlv, ?_, hno, ?_, hp.2.2.2.2.2.2⟩, hm, hgr, htab, hrep⟩
  · simp only [not_or] at hp'
    obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := hp'
    rw [hp.2.2.2.1 p fun hw ↦ ?_]
    · exact M.out p (by simp only [not_or]; exact ⟨h1, h2, ⟨h3, h4⟩, h5⟩)
    · rcases hw with h | h | (h | h) | h
      · exact h1 h
      · exact h2 (hscr p h)
      · exact h3 h
      · exact h4 h
      · exact h5 (hnn p h)
  · exact (hown p ho).imp_right (Or.imp_left (hnn p))
  · rw [block_ne (by decide) hm] at hsrc ⊢
    rcases hsrc _ (List.mem_singleton_self _) with h | h
    · refine .inl ?_
      unfold block at h ⊢
      split at h
      · cases h
      · rename_i h0
        rw [ite_eq_right h0, ← List.mem_singleton.1 h]
    · exact .inr fun b hb ↦ by obtain rfl := List.mem_singleton.1 hb; exact h
  · rw [regions_ne hm] at e3 e5 ⊢
    have hbn := e3 _ (List.mem_singleton_self _)
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_, List.pairwise_cons.2 ⟨fun r hr ↦ ?_,
      List.pairwise_singleton _ _⟩⟩⟩
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact d1
      rcases List.mem_cons.1 hr with rfl | hr
      · exact d2
      obtain rfl := List.mem_singleton.1 hr
      exact hbn
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact d4
      exact e5 r hr
    · obtain rfl := List.mem_singleton.1 hr
      rcases hsrc (blkOf 16 ctrl' t'.mask) (by rw [block_ne (by decide) hm]; exact List.mem_singleton_self _) with h | h
      · exact d6 _ (block_regions h)
      · exact apart_of_bytes d2 hbn (Nat.succ_pos _) (by unfold blkOf; simp only; omega) fun p h1 h2 ↦
          (handed_byte h h2).2.2 h1

/-- **A byte off the block.** -/
theorem Mid.off (M : Mid rt n σ0 ctrl0 mask0 m0 σ ctrl mask m) {p : BitVec 64} (h1 : (m0.dmem.get? p).isSome)
    (h2 : ¬σ0.own p) (h3 : ¬InRegions (block 16 ctrl0 mask0) p) : ¬InRegions (block 16 ctrl mask) p := fun h ↦ by
  rcases M.src h with h | h | h
  · exact h2 h
  · rw [Option.isNone_iff_eq_none.1 h] at h1; cases h1
  · exact h3 h

/-- **`TablePost` from the entry**, the registers and the table's bytes given. -/
theorem Mid.post {K V : Type} [DecidableEq K] {E : DataMem → BitVec 64 → K → V → Prop} {hash : K → Nat}
    {t0 t' : RawTable K V} {mp' : K → Option V} (M : Mid rt n σ0 ctrl0 t0.mask m0 σ ctrl t'.mask m)
    (hsv : ∀ r, calleeSaved r = true → reg m r = reg m0 r) (hdf : m.df = false)
    (htab : RawTableAtBy 16 E m.dmem (reg m0 .rdi) ctrl t') (hrep : t'.Rep hash mp') :
    TablePost 16 E hash 0 rt n σ0 ctrl0 t0 mp' m0 m ∧ HoleKept m0 m :=
  ⟨⟨hdf, σ, ctrl, t', ⟨⟨hsv, fun p _ h ↦ M.kept p h⟩, M.inv, M.la, M.out, fun p hp ↦ by
      rcases M.own p hp with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h)), M.got, M.thr⟩, M.own, htab, hrep, Nat.zero_le _, M.blk, M.live, M.moved, M.hdr, M.disj⟩,
    M.hole⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
