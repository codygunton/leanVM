module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Table
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Bus.X64.LayoutTables.Term.Call
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit

/-!
# `coords`: a step from a cut

A cut's regions past the five every cut has lie in the blocks the call allocated, in the inputs' blocks or
in the slice (`RegIn`): none of them the runtime's, none of them holding a GOT slot's byte (`blk_of_in`), so
the runtime and the heap hold across a leaf that writes the frame, the result or those regions (`mem_leaf`).
The alignment facts every cut has hold (`aligned_ok`). At the return the heap is `CoordFromIterPost`'s
(`exit_done`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- The range `(b, n)` lies in the block `x`. -/
def Within (b : BitVec 64) (n : Nat) (x : Blk) : Prop := x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fss : List (List FormRs)}
  {rows : List FormsShape} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A cut's regions past the first five** each lie in a block the call allocated, an input block or the
slice. -/
def RegIn (news : List Blk) (rows : List FormsShape) (sl : Blk) (c : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r, 5 ≤ r → ∀ b n, (c.regions g)[r]? = some (b, n) → ∃ x ∈ news ++ inBlocks rows ++ [sl], Within b n x

/-- A range in a block apart from the GOT slots is apart from them. -/
theorem gotApart_within {b : BitVec 64} {n : Nat} {x : Blk} (hx : GotApart x.1 x.2)
    (hnw : x.1.toNat + x.2 ≤ 2 ^ 64) (hw : Within b n x) : GotApart b n := by
  intro l hl i hi hin
  refine hx l hl i hi ?_
  unfold Within at hw
  unfold InRange at hin ⊢
  have hb := BitVec.toNat_sub (gotAddr l + BitVec.ofNat 64 i) b
  have hx' := BitVec.toNat_sub (gotAddr l + BitVec.ofNat 64 i) x.1
  set p := (gotAddr l + BitVec.ofNat 64 i).toNat
  have hp := (gotAddr l + BitVec.ofNat 64 i).isLt
  have hbl := b.isLt
  rw [hb] at hin
  rw [hx']
  by_cases h1 : b.toNat ≤ p
  · rw [show 2 ^ 64 - b.toNat + p = (p - b.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hin
    rw [show 2 ^ 64 - x.1.toNat + p = (p - x.1.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hin
    omega

/-- **The regions past the first five**: below `2^64` bytes, apart from the GOT slots, none of the runtime's. -/
theorem blk_of_in (hpre : CoordFromIterPre rt S σ0 fss rows m0) {news : List Blk} {σ : RtState}
    {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) (hl : σ.live.Perm (news ++ σ0.live))
    (hnb : ∀ b ∈ news, NewBlk σ0 m0 σ d b.1 b.2)
    (hreg : RegIn news rows (reg m0 .rsi, 24 * fss.length) c g) :
    ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) := by
  intro r hr b n hb
  obtain ⟨x, hx, hw⟩ := hreg r hr b n hb
  obtain ⟨-, -, -, -, -, -, -, -, hbl, -, hsm, hno, -, hgs, hdis⟩ := pre_parts hpre
  have hbn := b.isLt
  -- the block's facts: live (or the slice), not wrapping, apart from the GOT slots, none of the runtime's
  have key : x.2 < 2 ^ 64 ∧ x.1.toNat + x.2 ≤ 2 ^ 64 ∧ GotApart x.1 x.2 ∧
      ∀ i < x.2, ¬σ.own (x.1 + BitVec.ofNat 64 i) := by
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | hx) | rfl
    · have hlive : x ∈ σ.live := hl.mem_iff.mpr (List.mem_append_left _ hx)
      obtain ⟨-, hnw, -, h63, -⟩ := hrt.1.2.1.2.2 x hlive
      exact ⟨by omega, hnw, hrt.1.2.2.2.1 x hlive, fun i hi => ((hnb x hx).2.2 i hi).2⟩
    · obtain ⟨hlive0, hmap, hnw⟩ := hbl x hx
      obtain ⟨-, -, -, h63, -⟩ := hpre.1.2.2.1.2.2 x hlive0
      refine ⟨by omega, hnw, hpre.1.2.2.2.2.1.2.1 x hlive0, fun i hi ho => ?_⟩
      rcases hrt.2 _ ho with h | h
      · exact hpre.1.2.2.1.1 x hlive0 i hi h
      · have := hmap i hi
        unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; exact absurd this (by simp)
    · have hnw := hdis.1 (reg m0 .rsi, 24 * fss.length) (by simp)
      have hn32 := (pre_parts hpre).2.2.2.1
      exact ⟨by simp only; omega, hnw, hgs, fun i hi ho => by
        have hin : InRegions [(reg m0 .rdi, 24), (reg m0 .rsi, 24 * fss.length)]
            (reg m0 .rsi + BitVec.ofNat 64 i) :=
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, DyingNext.inRange_off hi (by unfold NoWrap at hnw; omega)⟩
        rcases hrt.2 _ ho with h | h
        · exact hno _ hin h
        · have := hsm i hi
          unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; exact absurd this (by simp)⟩
  obtain ⟨hx2, hnw, hga, hown⟩ := key
  unfold Within at hw
  refine ⟨by omega, gotApart_within hga hnw ⟨hw.1, hw.2⟩, fun i hi => ?_⟩
  have he : b + BitVec.ofNat 64 i = x.1 + BitVec.ofNat 64 (b.toNat + i - x.1.toNat) :=
    BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
  rw [he]
  exact hown _ (by omega)

/-- **The regions past the first five are off the stack.** -/
theorem reg_not_stack (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx F S [] σ0 m0)
    {news : List Blk} {σ : RtState} {d : MachineData} (hnb : ∀ b ∈ news, NewBlk σ0 m0 σ d b.1 b.2)
    (hreg : RegIn news rows (reg m0 .rsi, 24 * fss.length) c g) :
    ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := by
  intro r hr b n hb i hi hs
  obtain ⟨x, hx, hw⟩ := hreg r hr b n hb
  obtain ⟨hS0, hS1⟩ := hC.stack
  unfold Within at hw
  have hbn := b.isLt
  have hst : ∀ y : BitVec 64, scratchRet m0 S y → (rspOf m0).toNat - S ≤ y.toNat ∧
      y.toNat < (rspOf m0).toNat + 8 := fun y hy => by
    unfold scratchRet at hy
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hy
    omega
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with (hx | hx) | rfl
  · have hnbx := hnb x hx
    have hnw := hnbx.2.1
    unfold NoWrap at hnw
    have he : b + BitVec.ofNat 64 i = x.1 + BitVec.ofNat 64 (b.toNat + i - x.1.toNat) :=
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
    rw [he] at hs
    exact newBlk_not_stack hC hnbx (by omega) hs
  · have hap := (pre_apart hpre).2.2.2.2 x hx
    have hnw := ((pre_parts hpre).2.2.2.2.2.2.2.2.1 x hx).2.2
    unfold NoWrap at hnw
    have h := hst _ hs
    rw [toNat_add_ofNat _ _ (by omega)] at h
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    omega
  · have hap := (pre_apart hpre).2.2.2.1
    have hnw := (pre_apart hpre).2.1
    obtain ⟨hw1, hw2⟩ := hw
    dsimp only at hw1 hw2
    unfold NoWrap at hnw
    have h := hst _ hs
    rw [toNat_add_ofNat _ _ (by omega)] at h
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    omega

/-- A leaf that writes within its ranges, each in a region, leaves the hole alone. -/
theorem inLim_hole (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk 5 [1] c lim = true) : HoleKept st.data st'.data :=
  HoleKept.of_sameOutside (hm.sameOutside_within hA.wf hw) fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    have hle := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hle
    have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    rw [sizeAt_of hb'] at hle
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := p) (n := sz) (by omega) (by omega)
    exact hA.wf.mapped q.1 b sz hb i hi

/-- **The heap across a leaf** whose writes are on the frame, the result or the regions past the first five,
those in a block allocated, an input block or the slice. -/
theorem mem_leaf (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx F S [] σ0 m0)
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : StdC c = true) {news : List Blk}
    (hM : Mem rt σ0 m0 news st.data) (hreg : RegIn news rows (reg m0 .rsi, 24 * fss.length) c g)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk 5 [1] c lim = true) : Mem rt σ0 m0 news st'.data := by
  have hstd := std_cut hpre hC hA hc
  obtain ⟨hdf, hh, σ, hrt, hlv, hnb⟩ := hM
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine ⟨(df_leaf hm).trans hdf, hh.trans (inLim_hole hA hm hw hl), σ,
    rtOk_leaf hC hA hstd hm hw hl hrt (blk_of_in hpre hrt hlv hnb hreg), hlv,
    fun b hb => (hnb b hb).kept hk⟩

/-- **The return**: the heap with the result's blocks, the result at RDI, as `CoordFromIterPost` says. -/
theorem exit_done (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx F S [] σ0 m0)
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : StdC c = true) {news : List Blk}
    (hM : Mem rt σ0 m0 news st.data) (hreg : RegIn news rows (reg m0 .rsi, 24 * fss.length) c g)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk 5 [1] c lim = true) (hx : ExOk F [1] c lim = true)
    (e1 : st'.pc = retOf m0) (e2 : rspOf st'.data = rspOf m0 + 8#64) (e3 : Saved m0 st'.data)
    (e4 : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out F [] σ0 S m0 q ∨ Unm m0 q))
    {b : Buf} {rows' : List (Buf × List CShape)} (hperm : news.Perm (coordssBlocks b rows'))
    (hres : CoordssIn st'.data.dmem (reg m0 .rdi) (coordsRs fss) b rows') :
    Done rt S σ0 fss m0 st' := by
  have hstd := std_cut hpre hC hA hc
  obtain ⟨-, h5, -⟩ := baseC hA hc
  have hM' := mem_leaf hpre hC hA hc hM hreg hm hw hl
  have hap := hM'.apart
  obtain ⟨hdf, hh, σ, hrt, hlv, hnb⟩ := hM'
  have hnw : NoWrap (reg m0 .rdi) 24 := (pre_apart hpre).1
  have hR : ∀ i ∈ [1], ∀ b n, (c.regions g)[i]? = some (b, n) → ∀ j < n,
      InRange (reg m0 .rdi) 24 (b + BitVec.ofNat 64 j) := fun i hi b n hb j hj => by
    simp only [List.mem_singleton] at hi
    subst hi
    rw [Cut.regions_get, rs_getC hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5]
    exact DyingNext.inRange_off hj (by omega)
  refine .inl ⟨e1, e2, σ, b, rows', ⟨e3, hrt.1.1, hrt.1.2.1,
    (exit_frame hC hA hstd hR hx e4).mono fun a h => h.imp_right (Or.imp_right (Or.imp_right
      fun h => h.resolve_left not_inRegions_nil)), fun a h => ?_, hrt.1.2.2⟩,
    fun a h => hrt.2 a h |>.imp_right id, hres, ⟨fun x hx => ?_, ?_, ?_⟩, hh, hdf⟩
  · rcases hrt.2 a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact handed_of hC (hnb x (hperm.mem_iff.mpr hx)) (fun _ h => h)
  · exact ((List.pairwise_append.mp hap).1.perm hperm fun h => DyingNext.apart_symm h)
  · exact hlv.trans (hperm.append_right _)

/-- **After a `malloc` of `n` bytes** from a leaf at RSP `F` below the entry's, the heap with the blocks
`news` before it: the call's effect on the cut's regions; its result `p` null with the heap as it was, or a
block of `n` bytes, 8-byte aligned (`8 ≤ n`), one more block allocated. -/
theorem malloc_after (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : StdC c = true) {news : List Blk}
    (hreg : RegIn news rows (reg m0 .rsi, 24 * fss.length) c g) {d1 d2 : MachineData}
    (hk1 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hh1 : HoleKept m0 d1) {σ1 : RtState} (hrt1 : RtOk rt σ0 m0 σ1 d1)
    (hl1 : σ1.live.Perm (news ++ σ0.live)) (hnb1 : ∀ b ∈ news, NewBlk σ0 m0 σ1 d1 b.1 b.2)
    {σ2 : RtState} {p : BitVec 64} {n : Nat} (h8 : 8 ≤ n)
    (hal : Allocated rt Sr σ1 σ2 d1 d2 p n (MallocAligned n)) (hdf2 : d2.df = false)
    {B : Cut2} {g' : Nat → BitVec 64} {q : Nat} :
    CallEff (c.envAt k g st.data) (Out F [] σ0 S m0) m0 B g' q []
      (fun a => σ1.own a ∨ scratch d1 Sr a ∨ False ∨ (d1.dmem.get? a).isNone) d1 d2 ∧
    ((p = 0 ∧ Mem rt σ0 m0 news d2) ∨ (p ≠ 0 ∧ p.toNat % 8 = 0 ∧ Mem rt σ0 m0 (news ++ [(p, n)]) d2)) := by
  have hstd := std_cut hpre hC hA hc
  have hk0 : Kept m0.dmem d1.dmem := hA.kept.trans hk1
  have hblk := blk_of_in (k := k) (st := st) hpre hrt1 hl1 hnb1 hreg
  obtain ⟨heff, hrt2⟩ := malloc_eff hC hSr hA hstd hk1 hrsp hrt1
    (fun r hr b n hb i hi => ⟨(hblk r hr b n hb).2.2 i hi,
      reg_not_stack (k := k) (st := st) hpre hC hnb1 hreg r hr b n hb i hi⟩) hal.1
  have hh2 := hh1.trans hal.2.2
  have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (d1.dmem.get? a).isNone := fun a h => by
    rcases hal.1.2.2.2.2.1 a h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  refine ⟨heff, ?_⟩
  rcases hal.2.1 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
  · exact .inl ⟨h0, hdf2, hh2, σ2, hrt2, by rw [hl2]; exact hl1,
      fun b hb => (hnb1 b hb).step hal.1.1.2 hown2⟩
  · refine .inr ⟨h0, hal8 3 (by decide) (by simpa using h8), hdf2, hh2, σ2, hrt2, ?_, fun b hb => ?_⟩
    · rw [hl2]
      exact ((hl1.cons _).trans (List.perm_middle.symm)).trans (by simp)
    · simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact (hnb1 b hb).step hal.1.1.2 hown2
      · exact newBlk_of_handed hk0 hrt1.2 hH

/-- **A leaf that calls `malloc`**, from a cut at RSP `F` below the entry's with the blocks `news`
allocated: the cut `B` after it, once the facts of `B` follow from the result (`hB`): null with the heap as
it was, or a block of the size asked, 8-byte aligned. -/
theorem malloc_call (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    (hmal : MallocSpec rt Sr)
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : StdC c = true) {news : List Blk}
    (hM : Mem rt σ0 m0 news st.data) (hreg : RegIn news rows (reg m0 .rsi, 24 * fss.length) c g)
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data) {i : Nat}
    (hpc : Stop.Ok (c.envAt k g st.data) k st1 (.call "malloc" i)) {B : Cut2} (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σ res resM c B p Sy lim [] [] = true)
    (hl : WriteOk 5 [1] c lim = true) (hsp : Sy.reg .rsp = some (.ptr 0 0))
    (h8 : 8 ≤ (reg st1.data .rdi).toNat)
    (hcov : (c.dirty ++ lim ++ []).all (covered σ (exOf res resM) c B) = true)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hB : ∀ st2 : MachineState, st2.data.df = false →
      ((reg st2.data .rax = 0 ∧ Mem rt σ0 m0 news st2.data) ∨ (reg st2.data .rax ≠ 0 ∧
        (reg st2.data .rax).toNat % 8 = 0 ∧
        Mem rt σ0 m0 (news ++ [(reg st2.data .rax, (reg st1.data .rdi).toNat)]) st2.data)) →
      Fresh2 m0 st2.data (Out F [] σ0 S m0) B (gC σ res resM (c.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (c.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (c.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (c.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σ res resM (c.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B P'
      (gC σ res resM (c.envAt k g st.data) st2.data) st2) st1 := by
  have hstd := std_cut hpre hC hA hc
  have hw : writesWithin Sy lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok; exact hok.1.1.1.1.2
  have hM1 := mem_leaf hpre hC hA hc hM hreg hm hw hl
  obtain ⟨hdf1, hh1, σ1, hrt1, hl1, hnb1⟩ := hM1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hsp]
    show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hstd.frame']
    exact BitVec.add_zero _
  have hPc := callee_rtPre hC hSr hrsp hk0 hrt1
  refine At2.call hA hm hpc (hmal σ1) ⟨hPc, by omega, hdf1⟩ hi hok
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    fun st2 ⟨⟨σ2, hal⟩, hdf2⟩ => ?_
  obtain ⟨heff, hmem⟩ := malloc_after (Sr := Sr) (B := B) (g' := gC σ res resM (c.envAt k g st.data) st2.data)
    (q := p) hpre hC hSr hA hc hreg hk1 hrsp hh1 hrt1 hl1 hnb1 h8 hal hdf2
  obtain ⟨hf, hal', hbd, hP⟩ := hB st2 hdf2 hmem
  refine ⟨heff, fun _ h => (by cases h), hf, hal', hbd, fun a h => ?_, hP⟩
  rcases h with h | h
  · exact .inl (covered_all (gC_gok _ _ _ _ _) hcov h)
  · exact .inr (.inl h)

end

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
