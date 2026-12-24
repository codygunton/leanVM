module

public import ProverAsm.Bus.X64.LayoutTables.Mem.Pair
public import ProverAsm.Bus.X64.LayoutTables.BytesOf

/-!
# `Flushes::memory` meets its contract

From `c4`: `drop_glue::<[Form]>(&prefix, 2)` frees `constant(SEP_MEM)`'s tree and the address's (`c4_step`, its
precondition `drop_pre`); the return (`c5_step`). Each new row is the 24 bytes `pair` copied from the frame, the
`Vec<Form>` the record there holds, whose blocks nothing wrote since (`newKeep`); the live blocks are the entry's less
the old buffers and the address's tree, plus the new buffers and the rows' blocks (`swap_final`). The cuts in order
give `memory_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Mem

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape hasWord usize_has live_pairwise)
open ProverAsm.Bus.X64.LayoutTables.Arith (blkIn_short)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.FlushesMemory

set_option Elab.async false

@[expose] public section

/-- The frame's 216 bytes. -/
abbrev InFr (m0 : MachineData) (a : BitVec 64) : Prop := InRange (frB 208 m0) 216 a

/-- `pair`'s postcondition with its runtime and new buffers named. -/
def PairBody [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (bP bL : Buf) (lP lL : Nat) (m m' : MachineData)
    (σ' : RtState) (bP' bL' : Buf) : Prop :=
  let a := reg m .rdi
  let old := bP.block 24 ++ bL.block 24
  RtPost rt S σ σ' (fun p ↦ InRange a 48 p ∨ InRegions old p) m m' ∧
    VecHdrAt m'.dmem a bP' (lP + 1) ∧ VecHdrAt m'.dmem (off a 24) bL' (lL + 1) ∧
    24 * bP'.cap < 2 ^ 63 ∧ 24 * bL'.cap < 2 ^ 63 ∧
    BytesAt m'.dmem bP'.ptr (bytesOf m.dmem bP.ptr (24 * lP) ++ bytesOf m.dmem (reg m .rsi) 24) ∧
    BytesAt m'.dmem bL'.ptr (bytesOf m.dmem bL.ptr (24 * lL) ++ bytesOf m.dmem (reg m .rdx) 24) ∧
    BlocksLive σ' m'.dmem (bP'.block 24 ++ bL'.block 24) ∧ SwapLive σ σ' old (bP'.block 24 ++ bL'.block 24) ∧
    (bP' = bP ∨ ∀ b ∈ bP'.block 24, Handed S σ σ' (InRegions old) m m' b.1 b.2) ∧
    (bL' = bL ∨ ∀ b ∈ bL'.block 24, Handed S σ σ' (InRegions old) m m' b.1 b.2) ∧
    NotOwned σ' [(a, 48)] ∧ m'.df = false

/-- The blocks the drop frees: `constant(SEP_MEM)`'s tree `t0` and the address's. -/
abbrev dropped (t0 tA : Option Node) : List (BitVec 64 × Nat) := [t0, tA].flatMap formBlocks

section
variable [Kraken.Labels]

/-- **After the drop**, at `c5`: as `Paired` at `pair`'s call (`d1`, `σ1`, the records `s`), `pair`'s effect to
`d` (`σ2`, the new buffers), the leaf to the drop's call `d2` writing the frame alone, and the drop's effect from
`d2` (`σ3`). -/
def Dropped (rt : Runtime) (Sr S : Nat) (σ0 : RtState) (m0 : MachineData) (bP bL : Buf) (lP lL : Nat) (fA : FormRs)
    (tA : Option Node) (vs : Vector FormRs 3) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d3 => ∃ σ1 d1 s σ2 bP' bL' d d2 σ3, d1.df = false ∧ RtOk rt σ0 m0 σ1 d1 ∧
    σ1.live.Perm (s.blocks (rC3 m0 fA vs) ++ σ0.live) ∧
    (∀ x ∈ s.blocks (rC3 m0 fA vs), NewBlk σ0 m0 σ1 d1 x.1 x.2) ∧ GAt (rC3 m0 fA vs) d1.dmem (frB 208 m0) s ∧
    KeptMine σ0 S m0 d1 ∧ Kept m0.dmem d1.dmem ∧ rspOf d1 = frB 208 m0 ∧ reg d1 .rdi = reg m0 .rdi ∧
    reg d1 .rsi = frB 208 m0 + BitVec.ofNat 64 104 ∧ reg d1 .rdx = frB 208 m0 + BitVec.ofNat 64 152 ∧
    PairBody rt Sr σ1 bP bL lP lL d1 d σ2 bP' bL' ∧
    SameOutside d.dmem d2.dmem (InFr m0) ∧ Kept d.dmem d2.dmem ∧ rspOf d2 = frB 208 m0 ∧
    RtPost rt Sr σ2 σ3 (InRegions (dropped (s.forms.headD none) tA)) d2 d3 ∧
    σ2.live.Perm (dropped (s.forms.headD none) tA ++ σ3.live) ∧ d3.df = false

end

/-! ## Bytes and blocks -/

omit [Host] in
/-- A byte of a region apart from another is not the other's. -/
theorem not_in_of_apart {b b' : BitVec 64} {n n' : Nat} (hap : Apart b n b' n') (hnw : NoWrap b n)
    (hnw' : NoWrap b' n') {i : Nat} (hi : i < n) : ¬InRange b' n' (b + BitVec.ofNat 64 i) := fun h => by
  unfold NoWrap at hnw hnw'
  unfold Apart at hap
  rw [inRange_iff hnw', toNat_add_ofNat _ _ (by omega)] at h
  omega

omit [Host] in
/-- A byte of a region apart from each of `L` is in none of them. -/
theorem not_inRegions_of_apart {x : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)}
    (hap : ∀ y ∈ L, Apart x.1 x.2 y.1 y.2) (hnw : NoWrap x.1 x.2) (hnwL : ∀ y ∈ L, NoWrap y.1 y.2) {i : Nat}
    (hi : i < x.2) : ¬InRegions L (x.1 + BitVec.ofNat 64 i) := fun ⟨y, hy, hin⟩ =>
  not_in_of_apart (hap y hy) hnw (hnwL y hy) hi hin

omit [Host] in
/-- **Counts of a list of blocks pairwise apart**, none empty, each a member of `M`: each at most `M`'s. -/
theorem count_le_of_apart {L M : List (BitVec 64 × Nat)} (hp : L.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    (hpos : ∀ x ∈ L, 0 < x.2) (hsub : ∀ x ∈ L, x ∈ M) (b : BitVec 64 × Nat) : L.count b ≤ M.count b := by
  have hnd : L.Nodup := hp.imp_of_mem fun {x y} hx _ h he => by
    subst he
    have := hpos x hx
    unfold Apart at h
    omega
  by_cases hb : b ∈ L
  · have h1 := List.nodup_iff_count_le_one.mp hnd b
    have h2 := List.count_pos_iff.mpr (hsub b hb)
    omega
  · rw [List.count_eq_zero.mpr hb]
    exact Nat.zero_le _

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fA : FormRs}
  {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}
  {xs : List (BitVec 64 × Nat)}

/-- The frame does not wrap. -/
theorem frame_nw (hC : Ctx 208 S xs σ0 m0) : NoWrap (frB 208 m0) 216 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  unfold NoWrap
  rw [rsp_sub (by omega)]
  omega

/-- A frame byte's index. -/
theorem fr_cases (hC : Ctx 208 S xs σ0 m0) {a : BitVec 64} (h : InFr m0 a) :
    ∃ j < 216, a = frB 208 m0 + BitVec.ofNat 64 j := by
  rw [InFr, inRange_iff (frame_nw hC)] at h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h.1 h.2
  exact ⟨j, hj, rfl⟩

/-- A byte the function only reads is not the frame's. -/
theorem fr_not_mine (hC : Ctx 208 S [] σ0 m0) {a : BitVec 64} (hm : Mine [] σ0 S m0 a) : ¬InFr m0 a := fun h => by
  obtain ⟨j, hj, rfl⟩ := fr_cases hC h
  exact hm.2.2.1 (frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2)

/-- A byte the runtime had or that was not data memory at the entry is not the frame's. -/
theorem fr_not_new (hC : Ctx 208 S [] σ0 m0) {a : BitVec 64} (hn : σ0.own a ∨ Unm m0 a) : ¬InFr m0 a := fun h => by
  obtain ⟨j, hj, rfl⟩ := fr_cases hC h
  exact (frame_byte hC hj).2.2.2.1 hn

/-- A byte of a leaf's writes to the frame. -/
theorem inLim_fr (hC : Ctx 208 S xs σ0 m0) {env : Env} (hb : env.regions[0]? = some (frB 208 m0, 216))
    {a : BitVec 64} (h : InLim env [(0, 0, 208)] a) : InFr m0 a := by
  obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  simp only at hb' h1 h2
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [InFr, inRange_iff (frame_nw hC)]
  omega

/-- A byte the runtime had or that was not data memory at the entry is not one the function only reads. -/
theorem new_not_mine {a : BitVec 64} (hn : σ0.own a ∨ Unm m0 a) (hm : Mine [] σ0 S m0 a) : False :=
  hn.elim hm.2.1 hm.not_unm

/-- The entry's blocks of `pre_disj`: pairwise apart, none wrapping. -/
theorem blks0_disj (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) :
    (∀ x ∈ blks0 bP bL tA tv, NoWrap x.1 x.2) ∧
      (blks0 bP bL tA tv).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  have hd := pre_disj h
  have hd2 := List.pairwise_append.mp hd.2
  exact ⟨fun x hx => hd.1 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)),
    (List.pairwise_cons.mp hd2.2.1).2⟩

/-- **An old buffer and a block of the address's tree are apart.** -/
theorem old_tA_apart (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {x y : BitVec 64 × Nat}
    (hx : x ∈ bP.block 24 ++ bL.block 24) (hy : y ∈ formBlocks tA) : Apart x.1 x.2 y.1 y.2 :=
  (List.pairwise_append.mp (blks0_disj h).2).2.2 x hx y (List.mem_append_left _ hy)

/-- **The `Flushes` and a block of the address's tree are apart.** -/
theorem self_tA_apart (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {y : BitVec 64 × Nat}
    (hy : y ∈ formBlocks tA) : Apart (reg m0 .rdi) 48 y.1 y.2 :=
  (List.pairwise_append.mp (pre_disj h).2).2.2 (reg m0 .rdi, 48) (by simp [rsA]) y
    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy)))

/-- A block of the entry's trees or an old buffer does not wrap. -/
theorem blk0_nw (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {x : BitVec 64 × Nat}
    (hx : x ∈ blks0 bP bL tA tv) : NoWrap x.1 x.2 := (blks0_disj h).1 x hx

/-- The `Flushes` does not wrap. -/
theorem self_nw (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) : NoWrap (reg m0 .rdi) 48 :=
  (rsA_ok h (r := (reg m0 .rdi, 48)) (by simp [rsA])).2.1.1

/-- **A byte of the address's tree is in neither the `Flushes` nor an old buffer.** -/
theorem tA_byte (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {p : BitVec 64}
    (hp : InRegions (formBlocks tA) p) : ¬InRange (reg m0 .rdi) 48 p ∧ ¬InRegions (bP.block 24 ++ bL.block 24) p := by
  obtain ⟨y, hy, i, hi, rfl⟩ := InRegions.cases hp
  have hny := blk0_nw h (List.mem_append_right _ (List.mem_append_left _ hy))
  refine ⟨not_in_of_apart (Tables.apart_symm (self_tA_apart h hy)) hny (self_nw h) hi,
    not_inRegions_of_apart (fun x hx => Tables.apart_symm (old_tA_apart h hx hy)) hny
      (fun x hx => blk0_nw h (List.mem_append_left _ hx)) hi⟩

/-- **A byte of the `Flushes` is in no block of the address's tree.** -/
theorem self_not_tA (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {i : Nat} (hi : i < 48) :
    ¬InRegions (formBlocks tA) (reg m0 .rdi + BitVec.ofNat 64 i) :=
  not_inRegions_of_apart (x := (reg m0 .rdi, 48)) (fun y hy => self_tA_apart h hy) (self_nw h)
    (fun y hy => blk0_nw h (List.mem_append_right _ (List.mem_append_left _ hy))) hi

/-- **A byte of an old buffer is in no block of the address's tree.** -/
theorem old_not_tA (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {p : BitVec 64}
    (hp : InRegions (bP.block 24 ++ bL.block 24) p) : ¬InRegions (formBlocks tA) p := by
  obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
  exact not_inRegions_of_apart (fun y hy => old_tA_apart h hx hy) (blk0_nw h (List.mem_append_left _ hx))
    (fun y hy => blk0_nw h (List.mem_append_right _ (List.mem_append_left _ hy))) hi

/-! ## The drop's call -/

/-- A byte of a range on the frame. -/
theorem fr_of (hC : Ctx 208 S [] σ0 m0) {o l : Nat} (hol : o + l ≤ 216) {a : BitVec 64}
    (h : InRange (frB 208 m0 + BitVec.ofNat 64 o) l a) : InFr m0 a := by
  obtain ⟨j, -, hj, rfl⟩ := frame_index hC hol h
  rw [InFr]
  exact inRange_add (by omega)

/-- A frame byte is on the stack. -/
theorem fr_stack (hC : Ctx 208 S [] σ0 m0) {a : BitVec 64} (h : InFr m0 a) : scratchRet m0 S a := by
  obtain ⟨j, hj, rfl⟩ := fr_cases hC h
  exact frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2

/-- A byte the runtime had or that was not data memory at the entry is not on the stack. -/
theorem new_not_stack (hC : Ctx 208 S [] σ0 m0) {a : BitVec 64} (hn : σ0.own a ∨ Unm m0 a) : ¬scratchRet m0 S a :=
  fun hs => by
    obtain ⟨hm, ho⟩ := stack_ok hC hs
    rcases hn with hn | hn
    · exact ho hn
    · unfold Unm at hn; rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm

omit [Host] in
/-- A byte of the blocks the drop frees: of `t0`'s or of the address's. -/
theorem drop_cases {t0 tA : Option Node} {p : BitVec 64} (h : InRegions (dropped t0 tA) p) :
    InRegions (formBlocks t0) p ∨ InRegions (formBlocks tA) p := by
  obtain ⟨x, hx, hin⟩ := h
  simp only [dropped, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
  exact hx.imp (fun hx => ⟨x, hx, hin⟩) fun hx => ⟨x, hx, hin⟩

omit [Host] in
/-- A block a live list holds once, not among those taken out, stays. -/
theorem live_of_swap {σ σ' : RtState} {old new : List (BitVec 64 × Nat)} (hsw : SwapLive σ σ' old new)
    {x : BitVec 64 × Nat} (hx : x ∈ σ.live) (hno : x ∉ old) : x ∈ σ'.live := by
  have := (hsw.count x).1
  rw [List.count_eq_zero.mpr hno] at this
  have := List.count_pos_iff.mpr hx
  exact List.count_pos_iff.mp (by omega)

/-- **`drop_glue::<[Form]>`'s precondition** at its call: RDI `prefix` at the frame's 32 (`constant(SEP_MEM)`, its
tree `t0` new, and the address's copy), RSI `2`. The regions' apartness is read at `pair`'s call `d1`, whose RSP is
the same. -/
theorem drop_pre (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hC : Ctx 208 S [] σ0 m0)
    (hSr : Sr + 208 ≤ S) {σ1 σ2 : RtState} {d1 d2 : MachineData} (hrsp1 : rspOf d1 = frB 208 m0)
    (hk01 : Kept m0.dmem d1.dmem) (hrt1 : RtOk rt σ0 m0 σ1 d1) (hR : RtPre rt Sr σ2 d2)
    (hrsp2 : rspOf d2 = frB 208 m0) (hk2 : Kept d1.dmem d2.dmem) (hdf : d2.df = false)
    (hrdi : reg d2 .rdi = frB 208 m0 + BitVec.ofNat 64 32) (hrsi : (reg d2 .rsi).toNat = 2) {t0 : Option Node}
    (hf0 : FormAt d2.dmem (frB 208 m0 + BitVec.ofNat 64 32) (constant eGen) t0)
    (hfA : FormAt d2.dmem (addrAt m0) fA tA)
    (hN : ∀ x ∈ formBlocks t0, x ∈ σ1.live ∧ NewBlk σ0 m0 σ1 d1 x.1 x.2)
    (hNp : (formBlocks t0).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    (hlive : ∀ x ∈ formBlocks t0 ++ formBlocks tA, x ∈ σ2.live) (hno : ∀ p, InFr m0 p → ¬σ2.own p) :
    DropFormsPre rt Sr σ2 [constant eGen, fA] [t0, tA] d2 := by
  obtain ⟨hE, hEp⟩ := entryRegs_ok h
  have hNpos : ∀ x ∈ formBlocks t0, x ∈ σ1.live ∧ NewBlk σ0 m0 σ1 d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hN x hx).1, (hN x hx).2, Tables.formBlocks_pos hx⟩
  let ws : List (Nat × Nat) := [(32, 48)]
  have hws : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 208 + 8 ∧ 0 < w.2 := by
    intro w hw
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    decide
  have hE' : ∀ e ∈ formBlocks tA, OffStack m0 S e.1 e.2 ∧ Mapped m0.dmem e.1 e.2 ∧ (∀ i < e.2, ¬σ0.own (off e.1 i)) ∧
      0 < e.2 := fun e he => hE e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
  have hEp' : (formBlocks tA).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    ((List.pairwise_cons.mp hEp).2).sublist (List.sublist_append_left _ _)
  have hD := disj_mix hC hSr hrsp1 hrt1 hk01 hws (List.pairwise_singleton _ _) hNpos (Kept.refl _) hNp hE' hEp'
  have hst : stackRegion d1 Sr = stackRegion d2 Sr := by simp only [stackRegion, hrsp1, hrsp2]
  have hfa : frameAreas 208 m0 ws = [(reg d2 .rdi, 24 * [constant eGen, fA].length)] := by
    rw [hrdi]; rfl
  rw [hfa, hst] at hD
  refine ⟨hR, hdf, by rw [hrsi]; rfl, rfl, fun i hi hi' => ?_, fun x hx => ?_, fun p ⟨r, hr, hp⟩ => ?_, ?_⟩
  · match i, hi with
    | 0, _ => rw [hrdi]; simpa [off] using hf0
    | 1, _ => rw [hrdi]; simpa [off, addrAt, BitVec.add_assoc] using hfA
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx
    refine ⟨hlive x (by simpa using hx), ?_, ?_⟩
    · rcases hx with hx | hx
      · exact fun i hi => hk2 _ ((hN x hx).2.1 i hi)
      · obtain ⟨-, hm, -⟩ := h.2.2.2.2.2.2.1.2.2.1 x (List.mem_append_left _ hx)
        exact fun i hi => (hk01.trans hk2) _ (hm i hi)
    · rcases hx with hx | hx
      · exact (hN x hx).2.2.1
      · exact (h.2.2.2.2.2.2.1.2.2.1 x (List.mem_append_left _ hx)).2.2
  · rw [List.mem_singleton] at hr
    subst hr
    simp only [hrdi] at hp
    exact hno p (fr_of hC (o := 32) (l := 48) (by omega) hp)
  · refine disjoint_perm hD (List.perm_iff_count.mpr fun a => ?_)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.count_cons, List.count_append]
    omega

/-- **`drop_glue::<[Form]>`**, from `c4` to `c5`: it frees `constant(SEP_MEM)`'s tree and the address's. -/
theorem c4_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 208 ≤ S)
    (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 208 (Out 208 (xsM m0 bP bL tA) σ0 S m0) (Hp σ0 m0) c4
      (Paired rt Sr S σ0 m0 bP bL lP lL fA tA vs) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 208 (Out 208 (xsM m0 bP bL tA) σ0 S m0)
      (Hp σ0 m0) c5 (Dropped rt Sr S σ0 m0 bP bL lP lL fA tA vs) g' st') st := by
  have hC := ctx h (by omega)
  have hCx := ctxM h (S := S) (by omega)
  have hstd : StdCut 208 1 [] (xsM m0 bP bL tA) σ0 S m0 c4 g := stdT hA rfl
  obtain ⟨σ1, d1, s, hdf1, hrt1, hperm1, hnb1, hat1, hkm1, hk01, hrsp1, hrdi1, hrsi1, hrdx1, haddr1, hpp⟩ := hA.p
  obtain ⟨σ2, bP', bL', hpb⟩ := hpp
  have hpb' : PairBody rt Sr σ1 bP bL lP lL d1 st.data σ2 bP' bL' := hpb
  obtain ⟨hpost, -, -, -, -, -, -, -, hswap, -, -, -, hdf2⟩ := hpb
  have hk1 : Kept d1.dmem st.data.dmem := hpost.1.2
  -- the records at `pair`'s call: `constant(SEP_MEM)` at the frame's 32, its tree `t0`
  have hfl : s.forms.length = 1 := hat1.2.2.2.1
  obtain ⟨t0, hsf⟩ : ∃ t0, s.forms = [t0] := List.length_eq_one_iff.mp hfl
  have hf0 := (hat1.2.2.2.2 0 (by decide) (by rw [hsf]; decide)).1
  simp only [hsf, List.getElem_cons_zero] at hf0
  have hsub0 : ∀ x ∈ formBlocks t0, x ∈ s.blocks (rC3 m0 fA vs) := fun x hx => by
    simp only [GShape.blocks, hsf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    exact .inr hx
  have hnb0 : ∀ x ∈ formBlocks t0, NewBlk σ0 m0 σ1 d1 x.1 x.2 := fun x hx => hnb1 x (hsub0 x hx)
  -- what `pair` may write and own
  have hown2 : ∀ p, σ2.own p → σ1.own p ∨ (d1.dmem.get? p).isNone ∨
      (InRange (reg m0 .rdi) 48 p ∨ InRegions (bP.block 24 ++ bL.block 24) p) := fun p ho => by
    rcases hpost.2.2.2.2.1 p ho with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · rw [hrdi1] at h1; exact .inr (.inr h1)
  have hpkeep : ∀ p, ¬σ1.own p → ¬scratch d1 Sr p → ¬InRange (reg m0 .rdi) 48 p →
      ¬InRegions (bP.block 24 ++ bL.block 24) p → (d1.dmem.get? p).isSome →
      st.data.dmem.get? p = d1.dmem.get? p := fun p h1 h2 h3 h4 h5 => hpost.2.2.2.1 p fun hr => by
    rcases hr with hr | hr | hr | hr
    · exact h1 hr
    · exact h2 hr
    · rw [hrdi1] at hr; exact hr.elim h3 h4
    · rw [Option.isNone_iff_eq_none.mp hr] at h5; cases h5
  -- `σ2` owns no byte of the stack
  have notOwn2 : ∀ p, scratchRet m0 S p → ¬σ2.own p := fun p hs ho => by
    obtain ⟨hm, hn⟩ := stack_ok hC hs
    rcases hown2 p ho with h1 | h1 | h1 | h1
    · rcases hrt1.2 p h1 with h2 | h2
      · exact hn h2
      · unfold Unm at h2; rw [Option.isNone_iff_eq_none.mp h2] at hm; cases hm
    · have := hk01 p hm; rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
    · rw [inRange_iff (self_nw h)] at h1
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1.1 h1.2
      exact (self_mine h hC hi).2.2.1 hs
    · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases h1
      exact (old_mine h hx hi).2.2.1 hs
  -- `t0`'s blocks and the address's tree across `pair`
  have new_keep : ∀ p, InRegions (formBlocks t0) p → st.data.dmem.get? p = d1.dmem.get? p := fun p hp => by
    obtain ⟨hn, hno, hst, hmap⟩ := newBlk_byte hC hnb0 hp
    refine hpkeep p hno (fun hs => hst (callee_out hC hSr hrsp1 hs).2.2) (fun h' => ?_) (fun h' => ?_) hmap
    · rw [inRange_iff (self_nw h)] at h'
      obtain ⟨i, hi, he⟩ := addr_of_range h'.1 h'.2
      exact new_not_mine hn (he ▸ self_mine h hC hi)
    · obtain ⟨x, hx, i, hi, he⟩ := InRegions.cases h'
      exact new_not_mine hn (he ▸ old_mine h hx hi)
  have tA_keep : ∀ p, InRegions (formBlocks tA) p → st.data.dmem.get? p = d1.dmem.get? p := fun p hp => by
    obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
    have hm := blks_mine h (List.mem_append_left _ hx) hi
    exact hpkeep _ (mine_not_own hrt1 hm) (fun hs => hm.2.2.1 (callee_out hC hSr hrsp1 hs).2.2) (tA_byte h hp).1
      (tA_byte h hp).2 (by rw [hkm1 _ hm]; exact hm.1)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC4 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := c4_regs
  have hw := callOk2_within c4_call
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InFr m0) := (hm.sameOutside_within hA.wf hw).mono
    fun a ha => inLim_fr hCx hb0 ha
  have hk2 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrsp2 : rspOf st1.data = frB 208 m0 := (hm.regs .rsp _ hr1).trans ((hstd.ptr 0).trans (BitVec.add_zero _))
  have hrdi2 : reg st1.data .rdi = frB 208 m0 + BitVec.ofNat 64 32 := (hm.regs .rdi _ hr2).trans (hstd.ptr 32)
  have hrsi2 : (reg st1.data .rsi).toNat = 2 := by rw [hm.regs .rsi _ hr3]; rfl
  have hk02 : Kept m0.dmem st1.data.dmem := hk01.trans (hk1.trans hk2)
  -- the frame's 32 to 80 (`prefix`): as at `pair`'s call
  have frame32 : ∀ i < 48, st1.data.dmem.get? (frB 208 m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) =
      d1.dmem.get? (frB 208 m0 + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) := fun i hi => by
    rw [untouched_same hm hb0 (o := 32) (n := 48) (by decide)
      (List.all_eq_true.mp c4_writes (32, 48) (List.mem_singleton_self _)) i hi]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hj : 32 + i < 216 := by omega
    obtain ⟨hm0, -, -, hno0, -⟩ := frame_byte hC hj
    exact hpkeep _ (frame_not_own hC hrt1 (frame_in hC hj).1 (frame_in hC hj).2)
      (frame_scratch hC hSr hrsp1 hj)
      (fun h' => (fr_not_mine hC (by
        rw [inRange_iff (self_nw h)] at h'
        obtain ⟨i', hi', he⟩ := addr_of_range h'.1 h'.2
        rw [he]; exact self_mine h hC hi')) (by rw [InFr]; exact inRange_add hj))
      (fun h' => by
        obtain ⟨x, hx, i', hi', he⟩ := InRegions.cases h'
        exact fr_not_mine hC (he ▸ old_mine h hx hi') (by rw [InFr]; exact inRange_add hj))
      (hk01 _ hm0)
  have hf0' : FormAt st1.data.dmem (frB 208 m0 + BitVec.ofNat 64 32) (constant eGen) t0 :=
    hf0.move (fun i hi => frame32 i (by omega)) fun p hp => by
      rw [hs1 p (fr_not_new hC (newBlk_byte hC hnb0 hp).1), new_keep p hp]
  have hfA' : FormAt st1.data.dmem (addrAt m0) fA tA :=
    haddr1.move (fun i hi => by
      have := frame32 (24 + i) (by omega)
      simpa only [addrAt, off, BitVec.add_assoc, ← BitVec.ofNat_add] using this) fun p hp => by
      obtain ⟨x, hx, i, hi, he⟩ := InRegions.cases hp
      rw [hs1 p (he ▸ fr_not_mine hC (blks_mine h (List.mem_append_left _ hx) hi)), tA_keep p hp]
  -- the runtime at the drop's call
  have hR : RtPre rt Sr σ2 st1.data :=
    ⟨callee_stackOk hC hSr hrsp2 hk02,
      rt.inv_frame σ2 _ _ hpost.2.1 fun p ho => hs1 p fun hf => notOwn2 p (fr_stack hC hf) ho,
      ProverAsm.Runtime.LibcWitness.LiveApart.kept hpost.2.2.1 hk2,
      fun p hp ho => notOwn2 p (callee_stack hC hSr hrsp2 hp).1 ho,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame hpost.2.2.2.2.2 fun l hl i hi => hs1 _ fun hf => by
        obtain ⟨j, hj, he⟩ := fr_cases hC hf
        exact frame_not_got hC hj hl hi he.symm,
      fun l hl i hi hs => hC.got l hl i hi (callee_stack hC hSr hrsp2 hs).1⟩
  -- the trees the drop frees are live
  have hlive : ∀ x ∈ formBlocks t0 ++ formBlocks tA, x ∈ σ2.live := fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · refine live_of_swap hswap (hperm1.mem_iff.mpr (List.mem_append_left _ (hsub0 x hx))) fun ho => ?_
      have hpos := Tables.formBlocks_pos hx
      have h0 := (hnb0 x hx).2.2 0 hpos
      exact new_not_mine h0.1 (old_mine h ho hpos)
    · refine live_of_swap hswap (hperm1.mem_iff.mpr (List.mem_append_right _
        (h.2.2.2.2.2.2.1.2.2.1 x (List.mem_append_left _ hx)).1)) fun ho => ?_
      have := old_tA_apart h ho hx
      have hpos := Tables.formBlocks_pos hx
      unfold Apart at this
      omega
  have hNp : (formBlocks t0).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    (live_pairwise hrt1 hperm1).sublist (by
      simp only [GShape.blocks, hsf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.sublist_append_right _ _)
  have hpre := drop_pre h hC hSr hrsp1 hk01 hrt1 hR hrsp2 (hk1.trans hk2) ((df_leaf hm).trans hdf2) hrdi2 hrsi2
    hf0' hfA'
    (fun x hx => ⟨hperm1.mem_iff.mpr (List.mem_append_left _ (hsub0 x hx)), hnb0 x hx⟩) hNp hlive
    fun p hf => notOwn2 p (fr_stack hC hf)
  refine Eventually.mono (At2.call hA hm hpc (hdrop σ2 [constant eGen, fA] [t0, tA]) hpre rfl (σ := []) (res := [])
    (resM := []) (p := 1) (lim := [(0, 0, 208)]) (clim := []) (cp := []) c4_call
    (Rc := fun a => σ2.own a ∨ scratch st1.data Sr a ∨ InRegions (dropped t0 tA) a ∨
      (st1.data.dmem.get? a).isNone) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨σ3, hpost3, hperm3, hdf3⟩
  refine ⟨⟨hpost3.2.2.2.1.mono fun a h => .inr (.inl h), fun a ha => ?_, fun r b n hr i hi ha => ?_, hpost3.1.2,
    hpost3.1.1⟩, nofun, fresh2_none (by decide), nofun, nofun,
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)),
    σ1, d1, s, σ2, bP', bL', st.data, st1.data, σ3, hdf1, hrt1, hperm1, hnb1, hat1, hkm1, hk01, hrsp1, hrdi1, hrsi1,
    hrdx1, hpb', hs1, hk2, hrsp2, by simpa only [hsf, List.headD_cons] using hpost3,
    by simpa only [hsf, List.headD_cons] using hperm3, hdf3⟩
  · -- the drop's footprint: outer memory, or not data memory at the entry
    rcases ha with ha | ha | ha | ha
    · rcases hown2 a ha with h1 | h1 | h1 | h1
      · exact (hrt1.2 a h1).imp_left .inl
      · exact .inr (unm_of_kept hk01 h1)
      · exact .inl (.inr (.inr ⟨_, List.mem_cons_self .., h1⟩))
      · obtain ⟨x, hx, hin⟩ := h1
        exact .inl (.inr (.inr ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), hin⟩))
    · exact .inl (callee_out hCx hSr hrsp2 ha).1
    · rcases drop_cases ha with ha | ha
      · exact (newBlk_byte hC hnb0 ha).1.imp_left .inl
      · obtain ⟨x, hx, hin⟩ := ha
        exact .inl (.inr (.inr ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), hin⟩))
    · exact .inr (unm_of_kept hk02 ha)
  · -- none of it is the frame's
    rcases r with _ | r
    · rw [hb0, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      have hf : InFr m0 (frB 208 m0 + BitVec.ofNat 64 i) := by rw [InFr]; exact inRange_add hi
      rcases ha with ha | ha | ha | ha
      · exact notOwn2 _ (fr_stack hC hf) ha
      · exact frame_scratch hC hSr hrsp2 hi ha
      · rcases drop_cases ha with ha | ha
        · exact frame_not_new hC hnb0 hi ha
        · obtain ⟨x, hx, j, hj, he⟩ := InRegions.cases ha
          exact fr_not_mine hC (he ▸ blks_mine h (List.mem_append_left _ hx) hj) hf
      · have := hk02 _ (frame_byte hC hi).1
        rw [Option.isNone_iff_eq_none.mp ha] at this
        cases this
    · rw [regT_none rfl (by omega)] at hr
      cases hr

/-! ## The return -/

/-- Where a run of `memory` ends: the return with `MemoryPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (bP bL : Buf) (lP lL : Nat) (fA : FormRs) (tA : Option Node)
    (vs : Vector FormRs 3) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemoryPost rt S σ0 bP bL lP lL fA tA vs m0 st.data) ∨
    AtStop st

omit [Host] in
/-- An old buffer's first bytes, as at the entry. -/
theorem bytesOf_old {d1 : DataMem} {b : Buf} {l : Nat} (hl : l ≤ b.cap)
    (hk : ∀ i < 24 * b.cap, l ≠ 0 → d1.get? (b.ptr + BitVec.ofNat 64 i) = m0.dmem.get? (b.ptr + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d1 b.ptr (24 * l) = NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l) := by
  unfold NativeRustcX64.bytesOf
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [hk i (by omega) (by omega)]

omit [Host] in
/-- A byte of a `Vec<Form>`'s element after `l` others, in its buffer. -/
theorem inBuf {d : DataMem} {a : BitVec 64} {b : Buf} {l : Nat} (hv : VecHdrAt d a b (l + 1)) {i : Nat}
    (hi : i < 24) : InRegions (b.block 24) (off b.ptr (24 * l) + BitVec.ofNat 64 i) := by
  have hc : b.cap ≠ 0 := by have := hv.2.2.2.1; omega
  refine ⟨(b.ptr, 24 * b.cap), by simp [Buf.block, hc], ?_⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by have := hv.2.2.2.1; omega)

/-- **The return**, from `c5`: `MemoryPost`. -/
theorem c5_step (hp : Placed code k) (h : MemoryPre rt S H σ0 bP bL lP lL fA tA vs tv m0) (hSr : Sr + 208 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 208 (Out 208 (xsM m0 bP bL tA) σ0 S m0) (Hp σ0 m0) c5
      (Dropped rt Sr S σ0 m0 bP bL lP lL fA tA vs) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 bP bL lP lL fA tA vs m0) st := by
  have hC := ctx h (by omega)
  have hCx := ctxM h (S := S) (by omega)
  have hstd : StdCut 208 1 [] (xsM m0 bP bL tA) σ0 S m0 c5 g := stdT hA rfl
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨σ1, d1, s, σ2, bP', bL', d, d2, σ3, hdf1, hrt1, hperm1, hnb1, hat1, hkm1, hk01, hrsp1, hrdi1, hrsi1,
    hrdx1, hpb, hsd, hkd, hrsp2, hpost3, hperm3, hdf3⟩ := hA.p
  obtain ⟨hpost, hvP, hvL, hcP, hcL, hbP, hbL, hlive2, hswap, hhP, hhL, hno2, hdf2⟩ := hpb
  have hk1 : Kept d1.dmem d.dmem := hpost.1.2
  -- the records at `pair`'s call
  obtain ⟨t0, hsf⟩ : ∃ t0, s.forms = [t0] := List.length_eq_one_iff.mp hat1.2.2.2.1
  simp only [hsf, List.headD_cons] at hpost3 hperm3
  have hvl : s.vecs.length = 2 := hat1.1.2.1
  obtain ⟨sP, sL, hsv⟩ : ∃ sP sL, s.vecs = [sP, sL] := by
    match hv : s.vecs, hvl with
    | [sP, sL], _ => exact ⟨sP, sL, rfl⟩
  have hst : s.t = [] := List.length_eq_zero_iff.mp hat1.1.1.1
  have hFP : FormsAt d1.dmem (off (frB 208 m0) 104) (row1 m0 fA vs) sP := by
    have := (hat1.1.2.2 0 (by decide) (by rw [hsv]; decide)).1
    simpa [hsv] using this
  have hFL : FormsAt d1.dmem (off (frB 208 m0) 152) ([constant eGen, fA] ++ col (reg m0 .rdx).toNat 0 :: vs.toList)
      sL := by
    have := (hat1.1.2.2 1 (by decide) (by rw [hsv]; decide)).1
    simpa [hsv] using this
  have hblk : s.blocks (rC3 m0 fA vs) = sP.blocks ++ sL.blocks ++ formBlocks t0 := by
    simp [GShape.blocks, Tables.tabsBlocks, hst, hsv, hsf, r0]
  have hnbS : ∀ x ∈ sP.blocks ++ sL.blocks ++ formBlocks t0, NewBlk σ0 m0 σ1 d1 x.1 x.2 := fun x hx =>
    hnb1 x (by rw [hblk]; exact hx)
  have hnbF : ∀ x ∈ sP.blocks ++ sL.blocks, NewBlk σ0 m0 σ1 d1 x.1 x.2 := fun x hx =>
    hnbS x (List.mem_append_left _ hx)
  have hnb0 : ∀ x ∈ formBlocks t0, NewBlk σ0 m0 σ1 d1 x.1 x.2 := fun x hx => hnbS x (List.mem_append_right _ hx)
  have hpwS : (sP.blocks ++ sL.blocks ++ formBlocks t0).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
    have := live_pairwise hrt1 hperm1
    rwa [hblk] at this
  -- what each call may own
  have hown2 : ∀ p, σ2.own p → σ1.own p ∨ (d1.dmem.get? p).isNone ∨
      (InRange (reg m0 .rdi) 48 p ∨ InRegions (bP.block 24 ++ bL.block 24) p) := fun p ho => by
    rcases hpost.2.2.2.2.1 p ho with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · rw [hrdi1] at h1; exact .inr (.inr h1)
  have hown3 := hpost3.2.2.2.2.1
  have hkd3 : Kept d.dmem st.data.dmem := hkd.trans hpost3.1.2
  -- the exit
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC5 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc c5_exit
  have hw5 : writesWithin wC5.S0 [(0, 0, 208)] = true := by decide +kernel
  have hs5 : SameOutside st.data.dmem st'.data.dmem (InFr m0) := (hm.sameOutside_within hA.wf hw5).mono
    fun a ha => inLim_fr hCx hb0 ha
  have hk5 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hkd5 : Kept d.dmem st'.data.dmem := hkd3.trans hk5
  -- a byte of `d` the drop and the exit leave
  have keep : ∀ p, ¬InFr m0 p → ¬σ2.own p → ¬scratchRet m0 S p → ¬InRegions (dropped t0 tA) p →
      (d.dmem.get? p).isSome → st'.data.dmem.get? p = d.dmem.get? p := fun p h1 h2 h3 h4 h5 => by
    rw [hs5 p h1, hpost3.2.2.2.1 p ?_, hsd p h1]
    rintro (h' | h' | h' | h')
    · exact h2 h'
    · exact h3 (callee_out hC hSr hrsp2 h').2.2
    · exact h4 h'
    · have := hkd p h5; rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
  -- what `σ3` owns
  have notOwn3 : ∀ p, ¬σ2.own p → (d.dmem.get? p).isSome → ¬InRegions (dropped t0 tA) p → ¬σ3.own p :=
    fun p h1 h2 h3 ho => by
      rcases hown3 p ho with h' | h' | h'
      · exact h1 h'
      · have := hkd p h2; rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
      · exact h3 h'
  -- a byte of `t0`'s tree: not the runtime's at `pair`'s call, data memory then, new
  have t0b : ∀ p, InRegions (formBlocks t0) p → ¬σ1.own p ∧ (d1.dmem.get? p).isSome ∧ (σ0.own p ∨ Unm m0 p) :=
    fun p hp => by
      obtain ⟨hn, hno, -, hmap⟩ := newBlk_byte hC hnb0 hp
      exact ⟨hno, hmap, hn⟩
  -- a byte where `pair` may have built its buffers
  have srcOk : ∀ p, (σ1.own p ∨ (d1.dmem.get? p).isNone ∨ InRegions (bP.block 24 ++ bL.block 24) p) →
      ¬InFr m0 p ∧ ¬scratchRet m0 S p ∧ ¬InRegions (dropped t0 tA) p := fun p hp => by
    have hcl : (σ0.own p ∨ Unm m0 p) ∨ Mine [] σ0 S m0 p := by
      rcases hp with hp | hp | hp
      · exact .inl (hrt1.2 p hp)
      · exact .inl (.inr (unm_of_kept hk01 hp))
      · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
        exact .inr (old_mine h hx hi)
    refine ⟨hcl.elim (fr_not_new hC) (fr_not_mine hC), hcl.elim (new_not_stack hC) (fun hm => hm.2.2.1),
      fun hd => ?_⟩
    rcases drop_cases hd with hd | hd
    · obtain ⟨hno, hmap, hn⟩ := t0b p hd
      rcases hp with hp | hp | hp
      · exact hno hp
      · rw [Option.isNone_iff_eq_none.mp hp] at hmap; cases hmap
      · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
        exact new_not_mine hn (old_mine h hx hi)
    · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hd
      have hm := blks_mine h (List.mem_append_left _ hx) hi
      rcases hp with hp | hp | hp
      · exact mine_not_own hrt1 hm hp
      · have := hk01 _ hm.1; rw [Option.isNone_iff_eq_none.mp hp] at this; cases this
      · exact (tA_byte h hd).2 hp
  -- the new buffers' bytes
  have bufB : ∀ p, InRegions (bP'.block 24 ++ bL'.block 24) p →
      (σ1.own p ∨ (d1.dmem.get? p).isNone ∨ InRegions (bP.block 24 ++ bL.block 24) p) ∧ ¬σ2.own p ∧
        (d.dmem.get? p).isSome := fun p hp => by
    obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
    obtain ⟨hl, hmap, -⟩ := hlive2 x hx
    refine ⟨?_, hpost.2.2.1.1 x hl i hi, hmap i hi⟩
    rcases List.mem_append.mp hx with hx | hx
    · rcases hhP with rfl | hH
      · exact .inr (.inr ⟨x, List.mem_append_left _ hx, inRange_add hi⟩)
      · exact ((hH x hx).2.2 i hi).1
    · rcases hhL with rfl | hH
      · exact .inr (.inr ⟨x, List.mem_append_right _ hx, inRange_add hi⟩)
      · exact ((hH x hx).2.2 i hi).1
  have keepB : ∀ p, InRegions (bP'.block 24 ++ bL'.block 24) p → st'.data.dmem.get? p = d.dmem.get? p :=
    fun p hp => by
      obtain ⟨hsrc, hno, hmap⟩ := bufB p hp
      obtain ⟨h1, h2, h3⟩ := srcOk p hsrc
      exact keep p h1 hno h2 h3 hmap
  -- the `Flushes`' bytes
  have flB : ∀ i < 48, ¬InFr m0 (reg m0 .rdi + BitVec.ofNat 64 i) ∧ ¬σ2.own (reg m0 .rdi + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 i) ∧
      ¬InRegions (dropped t0 tA) (reg m0 .rdi + BitVec.ofNat 64 i) ∧
      (d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := fun i hi => by
    have hm := self_mine h hC hi
    refine ⟨fr_not_mine hC hm, fun ho => hno2 _ ⟨_, List.mem_singleton_self _, by rw [hrdi1]; exact inRange_add hi⟩ ho,
      hm.2.2.1, fun hd => ?_, hk1 _ (by rw [hkm1 _ hm]; exact hm.1)⟩
    rcases drop_cases hd with hd | hd
    · exact new_not_mine (t0b _ hd).2.2 hm
    · exact self_not_tA h hi hd
  have keepFl : ∀ i < 48, st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
      d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := flB i hi
    exact keep _ h1 h2 h3 h4 h5
  -- the rows' blocks
  have freshB : ∀ p, InRegions (sP.blocks ++ sL.blocks) p → st'.data.dmem.get? p = d1.dmem.get? p ∧
      ¬σ3.own p ∧ (σ0.own p ∨ Unm m0 p) := fun p hp => by
    obtain ⟨hn, hno, hst, hmap⟩ := newBlk_byte hC hnbF hp
    have hnS : ¬InRange (reg m0 .rdi) 48 p := fun h' => by
      rw [inRange_iff (self_nw h)] at h'
      obtain ⟨i, hi, he⟩ := addr_of_range h'.1 h'.2
      exact new_not_mine hn (he ▸ self_mine h hC hi)
    have hnO : ¬InRegions (bP.block 24 ++ bL.block 24) p := fun h' => by
      obtain ⟨x, hx, i, hi, he⟩ := InRegions.cases h'
      exact new_not_mine hn (he ▸ old_mine h hx hi)
    have hk : d.dmem.get? p = d1.dmem.get? p := hpost.2.2.2.1 p fun hr => by
      rcases hr with hr | hr | hr | hr
      · exact hno hr
      · exact hst (callee_out hC hSr hrsp1 hr).2.2
      · rw [hrdi1] at hr; exact hr.elim hnS hnO
      · rw [Option.isNone_iff_eq_none.mp hr] at hmap; cases hmap
    have hno2' : ¬σ2.own p := fun ho => by
      rcases hown2 p ho with h1 | h1 | h1 | h1
      · exact hno h1
      · rw [Option.isNone_iff_eq_none.mp h1] at hmap; cases hmap
      · exact hnS h1
      · exact hnO h1
    have hnd : ¬InRegions (dropped t0 tA) p := fun hd => by
      rcases drop_cases hd with hd | hd
      · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
        obtain ⟨y, hy, hin⟩ := hd
        have hap := (List.pairwise_append.mp hpwS).2.2 x hx y hy
        exact not_in_of_apart hap (hnbF x hx).2.1 (hnb0 y hy).2.1 hi hin
      · obtain ⟨x, hx, i, hi, he⟩ := InRegions.cases hd
        exact new_not_mine hn (he ▸ blks_mine h (List.mem_append_left _ hx) hi)
    have hmd : (d.dmem.get? p).isSome := hk1 _ hmap
    exact ⟨(keep p (fr_not_new hC hn) hno2' hst hnd hmd).trans hk, notOwn3 p hno2' hmd hnd, hn⟩
  -- the rows `pair` appended: the frame's 24 bytes at its call, in the new buffers
  have hfm : ∀ o, o + 24 ≤ 216 → Mapped d1.dmem (frB 208 m0 + BitVec.ofNat 64 o) 24 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk01 _ (frame_byte hC (j := o + i) (by omega)).1
  have inB : ∀ {b : Buf} {a : BitVec 64} {l : Nat}, VecHdrAt d.dmem a b (l + 1) →
      (∀ x ∈ b.block 24, x ∈ bP'.block 24 ++ bL'.block 24) → ∀ i < 24,
      InRegions (bP'.block 24 ++ bL'.block 24) (off b.ptr (24 * l) + BitVec.ofNat 64 i) := fun hv hs i hi => by
    obtain ⟨x, hx, hin⟩ := inBuf hv hi
    exact ⟨x, hs x hx, hin⟩
  have sameP : Same d1.dmem st'.data.dmem (off (frB 208 m0) 104) (off bP'.ptr (24 * lP)) 24 := fun i hi => by
    rw [keepB _ (inB hvP (fun x hx => List.mem_append_left _ hx) i hi), get?_of_bytesOf hbP (by rw [hrsi1]; exact hfm 104 (by omega)) i hi,
      hrsi1]
  have sameL : Same d1.dmem st'.data.dmem (off (frB 208 m0) 152) (off bL'.ptr (24 * lL)) 24 := fun i hi => by
    rw [keepB _ (inB hvL (fun x hx => List.mem_append_right _ hx) i hi), get?_of_bytesOf hbL (by rw [hrdx1]; exact hfm 152 (by omega)) i hi,
      hrdx1]
  have hFP' : FormsAt st'.data.dmem (off bP'.ptr (24 * lP)) (row1 m0 fA vs) sP :=
    FormsAt.move hFP sameP fun p ⟨x, hx, hin⟩ => (freshB p ⟨x, List.mem_append_left _ hx, hin⟩).1
  have hFL' : FormsAt st'.data.dmem (off bL'.ptr (24 * lL))
      ([constant eGen, fA] ++ col (reg m0 .rdx).toNat 0 :: vs.toList) sL :=
    FormsAt.move hFL sameL fun p ⟨x, hx, hin⟩ => (freshB p ⟨x, List.mem_append_right _ hx, hin⟩).1
  -- the old rows' bytes
  have hlen : ∀ (dd : DataMem) (a : BitVec 64) (n : Nat), (NativeRustcX64.bytesOf dd a n).length = n := by
    simp [NativeRustcX64.bytesOf]
  have oldB : ∀ {b b' : Buf} {l : Nat} {q : BitVec 64}, (∀ x ∈ b.block 24, x ∈ bP.block 24 ++ bL.block 24) →
      l ≤ b.cap → VecHdrAt d.dmem (reg m0 .rdi) b' (l + 1) ∨ VecHdrAt d.dmem (off (reg m0 .rdi) 24) b' (l + 1) →
      (∀ x ∈ b'.block 24, x ∈ bP'.block 24 ++ bL'.block 24) →
      BytesAt d.dmem b'.ptr (NativeRustcX64.bytesOf d1.dmem b.ptr (24 * l) ++ NativeRustcX64.bytesOf d1.dmem q 24) →
      BytesAt st'.data.dmem b'.ptr (NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l)) := fun hs hl hv hs' hb => by
    have h1 := bytesAt_left hb
    rw [bytesOf_old hl fun i hi hl0 => hkm1 _ (old_mine h (hs _ (by
      rw [Buf.block, if_neg (by omega)]; exact List.mem_singleton_self _)) hi)] at h1
    intro i hi
    rw [hlen] at hi
    have hv' : VecHdrAt d.dmem _ b' (l + 1) := hv.elim id id
    have hc := hv'.2.2.2.1
    refine (keepB _ ⟨(b'.ptr, 24 * b'.cap), hs' _ (by rw [Buf.block, if_neg (by omega)]; exact List.mem_singleton_self _),
      inRange_add (by omega)⟩).trans (h1 i (by rw [hlen]; exact hi))
  -- what `σ3` owns, and the bytes the function may write
  have own3 : ∀ p, σ3.own p → σ0.own p ∨ Unm m0 p ∨ InRegions (xsM m0 bP bL tA) p := fun p ho => by
    rcases hown3 p ho with h' | h' | h'
    · rcases hown2 p h' with h1 | h1 | h1 | h1
      · exact (hrt1.2 p h1).elim .inl (.inr ∘ .inl)
      · exact .inr (.inl (unm_of_kept hk01 h1))
      · exact .inr (.inr ⟨_, List.mem_cons_self .., h1⟩)
      · obtain ⟨x, hx, hin⟩ := h1
        exact .inr (.inr ⟨x, List.mem_cons_of_mem _ (List.mem_append_left _ hx), hin⟩)
    · exact .inr (.inl (unm_of_kept (hk01.trans (hk1.trans hkd)) h'))
    · rcases drop_cases h' with h' | h'
      · exact (t0b p h').2.2.elim .inl (.inr ∘ .inl)
      · obtain ⟨x, hx, hin⟩ := h'
        exact .inr (.inr ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ hx), hin⟩)
  have own3fr : ∀ p, σ3.own p → ¬InFr m0 p := fun p ho => by
    rcases own3 p ho with h' | h' | h'
    · exact fr_not_new hC (.inl h')
    · exact fr_not_new hC (.inr h')
    · exact fr_not_mine hC (xs_mine h hC h')
  have hframe := exit_frame hCx hA hstd (R := fun _ => False) (fun i hi => nomatch hi) (by decide +kernel) e4
  -- the buffers stay live
  have liveB : ∀ x ∈ bP'.block 24 ++ bL'.block 24, x ∈ σ3.live := fun x hx => by
    have hl := (hlive2 x hx).1
    have hpos := (hpost.2.2.1.2.2 x hl).2.2.2.2.1
    have hnd : x ∉ dropped t0 tA := fun hd => by
      have hb := bufB _ ⟨x, hx, inRange_add (k := 0) hpos⟩
      exact (srcOk _ hb.1).2.2 ⟨x, hd, inRange_add hpos⟩
    have := hperm3.count_eq x
    rw [List.count_append, List.count_eq_zero.mpr hnd] at this
    have := List.count_pos_iff.mpr hl
    exact List.count_pos_iff.mp (by omega)
  -- a byte of a new buffer: not `σ3`'s
  have notOwnB : ∀ p, InRegions (bP'.block 24 ++ bL'.block 24) p → ¬σ3.own p := fun p hp => by
    obtain ⟨hsrc, hno, hmap⟩ := bufB p hp
    exact notOwn3 p hno hmap (srcOk p hsrc).2.2
  have liftH : ∀ {x : BitVec 64 × Nat}, x ∈ bP'.block 24 ++ bL'.block 24 →
      Handed Sr σ1 σ2 (InRegions (bP.block 24 ++ bL.block 24)) d1 d x.1 x.2 →
      Handed S σ0 σ3 (InRegions (bP.block 24 ++ bL.block 24)) m0 st'.data x.1 x.2 := fun hx hH =>
    ⟨fun i hi => hkd5 _ (hH.1 i hi), hH.2.1, fun i hi => by
      have hin : InRegions (bP'.block 24 ++ bL'.block 24) (x.1 + BitVec.ofNat 64 i) := ⟨x, hx, inRange_add hi⟩
      obtain ⟨hsrc, -, -⟩ := hH.2.2 i hi
      refine ⟨?_, notOwnB _ hin, (srcOk _ hsrc).2.1⟩
      rcases hsrc with h' | h' | h'
      · exact (hrt1.2 _ h').elim .inl (.inr ∘ .inl)
      · exact .inr (.inl (unm_of_kept hk01 h'))
      · exact .inr (.inr h')⟩
  refine .done _ (.inl ⟨e1, e2, σ3, bP', bL', sP, sL, ⟨e3, rt.inv_frame σ3 _ _ hpost3.2.1 fun p ho =>
      hs5 p (own3fr p ho), ProverAsm.Runtime.LibcWitness.LiveApart.kept hpost3.2.2.1 hk5,
      hframe.mono fun p hp => ?_, fun p ho => ?_,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame hpost3.2.2.2.2.2 fun l hl i hi => hs5 _ fun hf => by
        obtain ⟨j, hj, he⟩ := fr_cases hC hf
        exact frame_not_got hC hj hl hi he.symm⟩,
    ?_, ?_, hcP, hcL,
    oldB (fun x hx => List.mem_append_left _ hx) h.2.1.1.2.2.2.1 (.inl (by rw [← hrdi1]; exact hvP))
      (fun x hx => List.mem_append_left _ hx) hbP,
    oldB (fun x hx => List.mem_append_right _ hx) h.2.1.2.1.2.2.2.1 (.inr (by rw [← hrdi1]; exact hvL))
      (fun x hx => List.mem_append_right _ hx) hbL,
    hFP', hFL', fun x hx => ⟨liveB x hx, fun i hi => hkd5 _ ((hlive2 x hx).2.1 i hi), (hlive2 x hx).2.2⟩, ?_,
    hhP.imp_right fun hH x hx => liftH (List.mem_append_left _ hx) (hH x hx),
    hhL.imp_right fun hH x hx => liftH (List.mem_append_right _ hx) (hH x hx),
    fun x hx => ⟨fun i hi => (freshB _ ⟨x, hx, inRange_add hi⟩).1 ▸ (hnbF x hx).1 i hi, (hnbF x hx).2.1,
      fun i hi => ⟨((freshB _ ⟨x, hx, inRange_add hi⟩).2.2).elim .inl (.inr ∘ .inl),
        (freshB _ ⟨x, hx, inRange_add hi⟩).2.1, newBlk_not_stack hC (hnbF x hx) hi⟩⟩,
    (List.pairwise_append.mp hpwS).1, fun p ⟨r, hr, hp⟩ => ?_, (df_leaf hm).trans hdf3⟩)
  · rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact hp.elim
    · obtain ⟨x, hx, hin⟩ := hp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (.inr (.inl (.inl hin)))
      · exact .inr (.inr (.inl (.inr ⟨x, hx, hin⟩)))
    · exact .inr (.inr (.inr hp))
  · rcases own3 p ho with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · obtain ⟨x, hx, hin⟩ := h'
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (.inr (.inl hin))
      · exact .inr (.inr (.inr ⟨x, hx, hin⟩))
  · exact VecHdrAt.move (by rw [← hrdi1]; exact hvP) fun i hi => keepFl i (by omega)
  · exact VecHdrAt.move (by rw [← hrdi1]; exact hvL) fun i hi => by
      have := keepFl (24 + i) (by omega)
      simpa only [off, BitVec.add_assoc, ← BitVec.ofNat_add] using this
  · -- the live blocks: the entry's less the old buffers and the address's tree, plus the new
    refine SwapLive.of_count (fun b => ?_) fun b => ?_
    · have c1 := hperm1.count_eq b
      have c2 := (hswap.count b).1
      have c3 := hperm3.count_eq b
      rw [hblk] at c1
      simp only [dropped, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at c1 c3 ⊢
      omega
    · have hd := blks0_disj h
      refine count_le_of_apart (hd.2.sublist (List.Sublist.append_left (List.sublist_append_left _ _) _))
        (fun x hx => ?_) (fun x hx => ?_) b
      · rcases List.mem_append.mp hx with hx | hx
        · simp only [Buf.block, List.mem_append] at hx
          rcases hx with hx | hx <;> split at hx <;> simp_all <;> omega
        · exact Tables.formBlocks_pos hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact (h.2.1.2.2.2.2 x hx).1
        · exact (h.2.2.2.2.2.2.1.2.2.1 x (List.mem_append_left _ hx)).1
  · rw [List.mem_singleton] at hr
    subst hr
    rw [inRange_iff (self_nw h)] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    obtain ⟨-, h2, -, h4, h5⟩ := flB i hi
    exact notOwn3 _ h2 h5 h4

/-- **`Flushes::memory` meets its contract**, with `malloc`'s, `col`'s, `counted`'s, `Flushes::pair`'s and
`drop_glue::<[Form]>`'s contracts for `Sr` bytes of stack. -/
theorem memory_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcol : ColSpec rt Sr)
    (hcnt : CountedClosureSpec rt Sr) (hpair : PairSpec rt Sr) (hdrop : DropFormsSpec rt Sr) : MemorySpec rt Sr := by
  intro S H σ0 bP bL lP lL fA tA vs tv hS m0 h
  have hSc : countedClosureStack Sr H + 208 ≤ S := hS
  have hSr : Sr + 208 ≤ S := by unfold memoryStack countedClosureStack specExtendStack at hS; omega
  have hS0 : 208 ≤ S := by omega
  rw [show Kraken.label! memoryLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr h) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m1_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b1_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (x1_step hp hcol hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c1_step hp hcnt hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c2_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m2_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b2_step hp hmal hSr h hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (m3_step hp h hS0 hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (b3_step hp h hS0 hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (x3_step hp hcnt hSc h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c3_step hp hpair hSr h hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (c4_step hp hdrop hSr h hA) fun st ⟨g, hA⟩ => ?_
  exact c5_step hp h hSr hA

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Mem.memory_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms memory_spec

end

end ProverAsm.Bus.X64.LayoutTables.Mem
