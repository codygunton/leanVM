module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Table
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Bus.X64.LayoutTables.Term.Call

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

end

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
