module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Contract
public import ProverAsm.Bus.X64.LayoutTables.Frame
public import ProverAsm.Bus.X64.LayoutTables.Heap
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Live
public import ProverX64V3Clmul.Runtime.Common
public import Elf.X64.Sym.Cfg.Got

/-!
# A drop's memory

The kit every drop of `Drops` shares. A drop has a frame of `F` bytes below the return address
(`LayoutTables.Frame` with `xs` the blocks it owns, which only `free` and its callees write), reads
the value's bytes `rs` and `free`'s GOT slot (the function's to read, `Mine`), and hands the blocks
`xs` to `free` or to callees that do.

Along the function the blocks are the live ones `L` and the freed ones (`Mem`): the runtime at some
`σ` owns what it owned at the entry, what was not data memory then and the freed blocks (`RtF`); its
live blocks are `L` and the others it had at the entry; a live block's bytes are as at the entry
(`Keep`); the hole as at the entry (`HoleKept`).

A cut of a drop is standard (`Std`): region 0 the frame, region 1 `free`'s GOT slot, its dirty
ranges on the frame. Its other regions lie in the value's bytes or in live blocks (`RegsIn`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (apart_symm inRange_off inRange_nat nodup_of_apart apart_of_mem)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion Disjoint)

set_option Elab.async false

@[expose] public section

/-! ## Definitions -/

section
variable [Kraken.Labels]

/-- **The runtime at `σ` in `d`**, the blocks `Fr` freed. -/
def RtF (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (Fr : List (BitVec 64 × Nat)) (σ : RtState)
    (d : MachineData) : Prop :=
  RtAt rt σ d.dmem ∧ ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions Fr a

/-- The live blocks' bytes as at the entry. -/
def Keep (m0 : MachineData) (L : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  ∀ b ∈ L, ∀ i < b.2, d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i)

/-- **The memory at a cut**, the blocks `L` of `xs` live and the others freed. -/
def Mem (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (xs L : List (BitVec 64 × Nat))
    (d : MachineData) : Prop :=
  ∃ Fr, d.df = false ∧ (L ++ Fr).Perm xs ∧
    (∃ σ σr, RtF rt σ0 m0 Fr σ d ∧ σ0.live.Perm (xs ++ σr) ∧ σ.live.Perm (L ++ σr)) ∧
    Keep m0 L d ∧ HoleKept m0 d

end

/-- **A standard cut**: region 0 the frame of `F` bytes, region 1 `free`'s GOT slot, its only label
region; its dirty ranges on the frame. -/
def Std (F : Nat) (c : Cut2) : Bool :=
  c.rs.take 2 == [(17, F + 8), (18, 8)] && c.labels == [(gotLabel "free", 1)] && DirtyOk F c

/-- A leaf's ranges are on the frame (region 0), below the return address. -/
def LimF (F : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ F)

/-- A range inside one of the ranges `os`. -/
def Inside (os : List (BitVec 64 × Nat)) (b : BitVec 64) (n : Nat) : Prop :=
  ∃ o ∈ os, ∃ j, j + n ≤ o.2 ∧ b = o.1 + BitVec.ofNat 64 j

/-- **A cut's regions past the frame and the GOT slot** lie in the value's bytes `rs` or in the live
blocks `L`. -/
def RegsIn [Kraken.Labels] (rs L : List (BitVec 64 × Nat)) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r b n, 2 ≤ r → (c.regions g)[r]? = some (b, n) → Inside rs b n ∨ Inside L b n

theorem scratch_ret {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) : scratchRet m S a := by
  unfold scratch at h; unfold scratchRet InRange at *; omega

/-! ## The entry -/

section
variable [Host] {rt : Runtime} {S F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

theorem in_rt (h : DropIn rt S σ0 rs xs m0) : RtPre rt S σ0 m0 := h.1

/-- The value's bytes and the blocks: none wrapping, pairwise apart and apart from the stack. -/
theorem in_apart (h : DropIn rt S σ0 rs xs m0) :
    (∀ r ∈ rs, NoWrap r.1 r.2 ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
        ∀ b ∈ xs, Apart r.1 r.2 b.1 b.2) ∧
      (∀ b ∈ xs, NoWrap b.1 b.2 ∧ Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) ∧
      xs.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨-, -, -, -, -, hnw, hpw⟩ := h
  rw [List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨-, ⟨hst, hxs⟩, hrx⟩ := hpw
  refine ⟨fun r hr => ⟨hnw r (List.mem_append_left _ hr), hrx r hr _ List.mem_cons_self,
    fun b hb => hrx r hr b (List.mem_cons_of_mem _ hb)⟩, fun b hb => ⟨hnw b (by simp [hb]),
    apart_symm (hst b hb)⟩, hxs⟩

/-- **A block's facts**: live, data memory, not wrapping, at a nonzero address, of at least one byte,
apart from the stack. -/
theorem blk_facts (h : DropIn rt S σ0 rs xs m0) {b : BitVec 64 × Nat} (hb : b ∈ xs) :
    b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 ∧ b.1.toNat + b.2 ≤ 2 ^ 64 ∧ b.1.toNat ≠ 0 ∧ 0 < b.2 ∧
      Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨hrt, -, -, hbl, -⟩ := id h
  obtain ⟨hlive, hmap, hnw⟩ := hbl b hb
  obtain ⟨-, -, h0, -, hpos, -⟩ := hrt.2.2.1.2.2 b hlive
  exact ⟨hlive, hmap, hnw, fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h)), hpos,
    ((in_apart h).2.1 b hb).2⟩

theorem blk_pos (h : DropIn rt S σ0 rs xs m0) : ∀ b ∈ xs, 0 < b.2 :=
  fun _ hb => (blk_facts h hb).2.2.2.2.1

theorem xs_nodup (h : DropIn rt S σ0 rs xs m0) : xs.Nodup :=
  nodup_of_apart (in_apart h).2.2 (blk_pos h)

omit [Host] in
/-- **A block's byte** is in the blocks' regions. -/
theorem blk_byte {b : BitVec 64 × Nat} (hb : b ∈ xs) {i : Nat} (hi : i < b.2) :
    InRegions xs (b.1 + BitVec.ofNat 64 i) :=
  ⟨b, hb, inRange_add hi⟩

/-- **A byte of a block** is in no other one. -/
theorem blk_not_in (h : DropIn rt S σ0 rs xs m0) {x y : BitVec 64 × Nat} (hx : x ∈ xs) (hy : y ∈ xs)
    (hne : x ≠ y) {i : Nat} (hi : i < y.2) : ¬InRange x.1 x.2 (y.1 + BitVec.ofNat 64 i) := fun hin => by
  have hap := apart_of_mem (in_apart h).2.2 hx hy hne
  obtain ⟨-, -, hnx, -⟩ := blk_facts h hx
  obtain ⟨-, -, hny, -⟩ := blk_facts h hy
  have h1 := inRange_nat hnx hin
  rw [toNat_add_ofNat _ _ (by omega)] at h1
  unfold Apart at hap; omega

/-- **The frame's context**: the blocks are data memory, none the runtime's, off the stack. -/
theorem ctx (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S) : Ctx rt F S xs σ0 m0 := by
  have hrt := in_rt h
  refine ⟨hrt, hS, fun a ha => ?_⟩
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  obtain ⟨hlive, hmap, hnw, -, -, hbs⟩ := blk_facts h hb
  exact ⟨hmap i hi, hrt.2.2.1.1 b hlive i hi, not_scratchRet_of_apart hnw hbs hrt.1.1 hrt.1.2.1 hi⟩

/-- **`free`'s GOT slot is the function's to read.** -/
theorem got_mine (h : DropIn rt S σ0 rs xs m0) {i : Nat} (hi : i < 8) :
    Mine xs σ0 S m0 (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -, -, hbl, -⟩ := h
  have hm : ("free" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  refine ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hm hi]; rfl, (hrt.2.2.2.2.1.1 _ hm).2.2 i hi,
    hrt.2.2.2.2.2 _ hm i hi, fun ⟨b, hb, hin⟩ => ?_⟩
  exact hrt.2.2.2.2.1.2.1 b (hbl b hb).1 _ hm i hi hin

/-- **A byte of the value** is the function's to read. -/
theorem obj_mine (h : DropIn rt S σ0 rs xs m0) {o : BitVec 64 × Nat} (ho : o ∈ rs) {j : Nat}
    (hj : j < o.2) : Mine xs σ0 S m0 (o.1 + BitVec.ofNat 64 j) := by
  have hrt := in_rt h
  obtain ⟨hnw, hst, hox⟩ := (in_apart h).1 o ho
  have hin : InRange o.1 o.2 (o.1 + BitVec.ofNat 64 j) := inRange_add hj
  refine ⟨h.2.2.1 o ho j hj, h.2.2.2.2.1 _ ⟨o, ho, hin⟩,
    not_scratchRet_of_apart hnw hst hrt.1.1 hrt.1.2.1 hj, fun ⟨b, hb, hinb⟩ => ?_⟩
  have hap := hox b hb
  obtain ⟨-, -, hnwb, -⟩ := blk_facts h hb
  have h1 := inRange_nat hnw hin
  have h2 := inRange_nat hnwb hinb
  unfold Apart at hap
  omega

/-- **A byte of a range inside the value** is the function's to read. -/
theorem inside_mine (h : DropIn rt S σ0 rs xs m0) {b : BitVec 64} {n : Nat} (hin : Inside rs b n)
    {j : Nat} (hj : j < n) : Mine xs σ0 S m0 (b + BitVec.ofNat 64 j) := by
  obtain ⟨o, ho, i, hi, rfl⟩ := hin
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact obj_mine h ho (by omega)

/-- The blocks are among the live ones at the entry, each once: the others `σr`. -/
theorem live_split (h : DropIn rt S σ0 rs xs m0) : ∃ σr, σ0.live.Perm (xs ++ σr) := by
  have hsub : xs.Subperm σ0.live := List.subperm_ext_iff.mpr fun b hb => by
    rw [List.count_eq_one_of_mem (xs_nodup h) hb]
    exact List.count_pos_iff.mpr (blk_facts h hb).1
  obtain ⟨l, hl, hs⟩ := hsub
  obtain ⟨σr, hp⟩ := hs.exists_perm_append
  exact ⟨σr, hp.trans (hl.append_right σr)⟩

/-- **The memory at the entry**: every block live, none freed. -/
theorem mem_entry (h : DropIn rt S σ0 rs xs m0) : Mem rt σ0 m0 xs xs m0 := by
  have hrt := in_rt h
  obtain ⟨σr, hσr⟩ := live_split h
  exact ⟨[], h.2.1, by simp, ⟨σ0, σr, ⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl h⟩, hσr, hσr⟩,
    fun _ _ _ _ => rfl, HoleKept.refl m0⟩

end

/-! ## Memory along the function -/

section
variable [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {xs : List (BitVec 64 × Nat)}

/-- **The memory, its live blocks reordered.** -/
theorem Mem.perm {L L' : List (BitVec 64 × Nat)} (hp : L.Perm L') {d : MachineData}
    (h : Mem rt σ0 m0 xs L d) : Mem rt σ0 m0 xs L' d := by
  obtain ⟨Fr, hdf, hLF, ⟨σ, σr, hrt, h0, h1⟩, hkeep, hhole⟩ := h
  exact ⟨Fr, hdf, (hp.append_right Fr).symm.trans hLF, ⟨σ, σr, hrt, h0, h1.trans (hp.append_right σr)⟩,
    fun b hb => hkeep b (hp.mem_iff.mpr hb), hhole⟩

/-- A live block is a block. -/
theorem Mem.mem {L : List (BitVec 64 × Nat)} {d : MachineData} (h : Mem rt σ0 m0 xs L d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) : b ∈ xs := by
  obtain ⟨Fr, -, hp, -⟩ := h
  exact hp.mem_iff.mp (List.mem_append_left _ hb)

theorem Mem.df {L : List (BitVec 64 × Nat)} {d : MachineData} (h : Mem rt σ0 m0 xs L d) : d.df = false :=
  h.choose_spec.1

/-- **A live block's bytes** read as at the entry. -/
theorem Mem.get {L : List (BitVec 64 × Nat)} {d : MachineData} (h : Mem rt σ0 m0 xs L d)
    {b : BitVec 64 × Nat} (hb : b ∈ L) {i : Nat} (hi : i < b.2) :
    d.dmem.get? (b.1 + BitVec.ofNat 64 i) = m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨Fr, -, -, -, hkeep, -⟩ := h
  exact hkeep b hb i hi

/-- **A byte of a range inside a live block** reads as at the entry. -/
theorem Mem.get_inside {L : List (BitVec 64 × Nat)} {d : MachineData} (h : Mem rt σ0 m0 xs L d)
    {b : BitVec 64} {n : Nat} (hin : Inside L b n) {j : Nat} (hj : j < n) :
    d.dmem.get? (b + BitVec.ofNat 64 j) = m0.dmem.get? (b + BitVec.ofNat 64 j) := by
  obtain ⟨y, hy, i, hi, rfl⟩ := hin
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.get hy (by omega)

/-- **What the runtime owns** along the function: the entry's, what was not data memory then, or a
block's byte. -/
theorem rtF_own {Fr L : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (hp : (L ++ Fr).Perm xs) (hrt : RtF rt σ0 m0 Fr σ d) {a : BitVec 64} (ha : σ.own a) :
    σ0.own a ∨ Unm m0 a ∨ InRegions xs a := by
  rcases hrt.2 a ha with h | h | ⟨f, hf, hin⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨f, hp.mem_iff.mp (List.mem_append_right _ hf), hin⟩)

/-- The runtime owns no byte the function only reads. -/
theorem rtF_not_mine {S : Nat} {Fr L : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (hp : (L ++ Fr).Perm xs) (hrt : RtF rt σ0 m0 Fr σ d) {a : BitVec 64} (ha : Mine xs σ0 S m0 a) :
    ¬σ.own a := fun ho => by
  rcases rtF_own hp hrt ho with h | h | h
  · exact ha.2.1 h
  · exact ha.not_unm h
  · exact ha.2.2.2 h

end

/-! ## The regions every cut has -/

section
variable [Host] {k : Nat} {rt : Runtime} {S F : Nat} {σ0 : RtState} {rs xs : List (BitVec 64 × Nat)}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem std_rs (hc : Std F c = true) {i : Nat} (hi : i < 2) : c.rs[i]? = [(17, F + 8), (18, 8)][i]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take, if_pos hi]

omit [Host] in
theorem std_dirty (hc : Std F c = true) : DirtyOk F c = true := by
  simp only [Std, Bool.and_eq_true] at hc
  exact hc.2

/-- **The bases of the regions every cut has**: the frame, `free`'s GOT slot. -/
theorem base0 (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 F ∧ g 18 = gotAddr "free" := by
  have hl : c.labels = [(gotLabel "free", 1)] := by
    simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have h1 := hA.m.labels (gotLabel "free") 1 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  have hr1 : (c.envAt k g st.data).regions[1]? = some (g 18, 8) := by
    show (c.regions g)[1]? = _
    rw [Cut.regions_get, std_rs hc (by decide)]; rfl
  rw [Env.base_eq hr1] at h1
  exact ⟨base17 hA, h1⟩

theorem region0 (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true)
    {d : MachineData} : (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, std_rs hc (by decide), ← (base0 hA hc).1]; rfl

theorem region1 (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true)
    {d : MachineData} : (c.envAt k g d).regions[1]? = some (gotAddr "free", 8) := by
  show (c.regions g)[1]? = _
  rw [Cut.regions_get, std_rs hc (by decide), ← (base0 hA hc).2]; rfl

/-- **A byte of a frame range**: data memory at the entry, not the runtime's, in no block, in no GOT
slot, on the scratch stack. -/
theorem lim_frame (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimF F lim = true) {d : MachineData} {a : BitVec 64}
    (ha : InLim (c.envAt k g d) lim a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions xs a ∧
      (∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∧ scratch m0 S a := by
  have hC := ctx h hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hlq := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlq
  rw [hlq.1, region0 hA hc, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [hlo] at h1 h2
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 F) (a := a) (n := F)
    (by rw [hlo]; omega) (by rw [hlo]; omega)
  obtain ⟨hm, ho, hout⟩ := frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2
  have hj' := frame_toNat hC (j := j) (by omega)
  refine ⟨hm, ho, fun h => hout (.inr (.inr h)), fun l hl t ht => frame_not_got hC (by omega) hl ht, ?_⟩
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, hj']
  omega

/-- **The memory across a leaf** that writes only the frame. -/
theorem mem_leaf (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimF F lim = true)
    {L : List (BitVec 64 × Nat)} (hM : Mem rt σ0 m0 xs L st.data) : Mem rt σ0 m0 xs L st'.data := by
  obtain ⟨Fr, hdf, hp, ⟨σ, σr, ⟨⟨hinv, hla, hgot⟩, hown⟩, h0, h1⟩, hkeep, hhole⟩ := hM
  have hso := hm.sameOutside_within hA.wf hw
  have hk := hm.kept_ro hA.wf
  have hfr := fun a (h' : InLim (c.envAt k g st.data) lim a) => lim_frame h hS hA hc hl h'
  refine ⟨Fr, hm.df.trans hdf, hp, ⟨σ, σr, ⟨⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun h' => ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot hso fun l hl i hi h' =>
      (hfr _ h').2.2.2.1 l hl i hi rfl⟩, hown⟩, h0, h1⟩, fun b hb i hi => ?_,
    hhole.trans (HoleKept.of_sameOutside hso fun a h' => hA.kept a (hfr a h').1)⟩
  · obtain ⟨hmap, hn0, hnt, -⟩ := hfr a h'
    rcases hown a ho with h'' | h'' | ⟨f, hf, hin⟩
    · exact hn0 h''
    · unfold Unm at h''; rw [Option.isNone_iff_eq_none.mp h''] at hmap; cases hmap
    · exact hnt ⟨f, hp.mem_iff.mp (List.mem_append_right _ hf), hin⟩
  · rw [← hkeep b hb i hi]
    exact hso _ fun h' => (hfr _ h').2.2.1 (blk_byte (hp.mem_iff.mp (List.mem_append_left _ hb)) hi)

/-- **A word of the value or of a live block**, loaded at a cut whose region `r` lies inside it. -/
theorem load_in (h : DropIn rt S σ0 rs xs m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std F c = true)
    {L : List (BitVec 64 × Nat)} (hM : Mem rt σ0 m0 xs L st.data) {r : Nat} {b : BitVec 64} {n o v : Nat}
    (hr : (c.regions g)[r]? = some (b, n)) (hin : Inside rs b n ∨ Inside L b n) (ho : o + 8 ≤ n)
    (hv : UsizeAt m0.dmem (b + BitVec.ofNat 64 o) v) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v := by
  refine DyingNext.load_usize ?_
  rw [DyingNext.base_of (env := c.envAt k g st.data) hr]
  refine UsizeAt.of_eq hv fun t ht => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rcases hin with hin | hin
  · exact mine_kept (ctx h hS) hA (std_dirty hc) (inside_mine h hin (by omega))
  · exact hM.get_inside hin (by omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops
