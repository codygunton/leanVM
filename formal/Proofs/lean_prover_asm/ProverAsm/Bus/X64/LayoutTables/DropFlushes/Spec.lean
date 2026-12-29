module

public import ProverAsm.Bus.X64.LayoutTables.DropFlushes.Walks
public import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Heavy

/-!
# `drop_glue::<Flushes>` meets its contract

**`dropFlushes_spec`** (`DropFlushesSpec`): from a `Flushes` with rows on both sides and forms in each row, the function
gives all its blocks back to the runtime: the forms' trees, the rows' buffers and the two outer buffers. It keeps all
other live blocks, the caller's registers, all other memory and the hole. It does not stop.

`RowsOk` restricts the contract to what `cpu::prove_execution` drops: each side of the six tables has rows, and each row
has forms. An empty `Vec` would have a buffer address that is no block.

Premises: `DropFormsHole`, the contract of `drop_glue::<[Form]>` with the bytes that it may release and the hole; it is
`DropFormsSpec` in the form that `tables` uses (writer: the port of `LayoutTables`). `FreeSpec` of the runtime.
-/

namespace ProverAsm.Bus.X64.LayoutTables.DropFlushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HeapRun
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.LayoutFlushesFlushes (code)

@[expose] public section

/-! ## The contracts -/

section
variable [Host]

/-- **`drop_glue::<[Form]>`'s contract**, with the bytes that it may release and the hole. -/
def DropFormsHole (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ fs ns, Spec (Kraken.label! dropFormsLabel) (DropFormsPre rt S σ fs ns) fun m m' =>
    ∃ σ', RtPostRel rt S σ σ' (InRegions (ns.flatMap formBlocks)) (InRegions (ns.flatMap formBlocks)) m m' ∧
      σ.live.Perm (ns.flatMap formBlocks ++ σ'.live) ∧ m'.df = false ∧ HoleKept m m'

/-- `drop_glue::<Flushes>`. -/
def dropFlushesLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout7FlushesEBF_"

/-- Both sides have rows, and each row has forms. -/
def RowsOk (f : FlushesRs) : Prop := f.push ≠ [] ∧ f.pull ≠ [] ∧ ∀ r ∈ f.push ++ f.pull, r ≠ []

/-- **`drop_glue::<Flushes>`'s precondition**, with `S` bytes of stack and the runtime at `σ`: the direction flag clear;
no live block on the stack; at RDI the `Flushes` `f` with the blocks of `s`, all live and different; its 48 bytes the
caller's, neither the runtime's nor in a live block nor on the stack. -/
structure DropFlushesPre (rt : Runtime) (S : Nat) (σ : RtState) (f : FlushesRs) (s : FlushesShape)
    (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  stk : ∀ q, scratchRet m S q → ∀ b ∈ σ.live, ¬InRange b.1 b.2 q
  rows : RowsOk f
  at_ : FlushesAt m.dmem (reg m .rdi) f s
  live : ∀ b ∈ s.blocks, b ∈ σ.live
  nodup : s.blocks.Nodup
  noWrap : NoWrap (reg m .rdi) 48
  hdr : ∀ q, InRange (reg m .rdi) 48 q → ¬σ.own q ∧ (∀ b ∈ σ.live, ¬InRange b.1 b.2 q) ∧ ¬scratchRet m S q

/-- **`drop_glue::<Flushes>`'s postcondition**: the runtime takes the blocks back; the other live blocks are kept. -/
def DropFlushesPost (rt : Runtime) (S : Nat) (σ : RtState) (s : FlushesShape) (m m' : MachineData) : Prop :=
  ∃ σ', RtPostRel rt S σ σ' (InRegions s.blocks) (InRegions s.blocks) m m' ∧ σ.live.Perm (s.blocks ++ σ'.live) ∧
    m'.df = false ∧ HoleKept m m'

/-- **`drop_glue::<Flushes>`'s contract.** -/
def DropFlushesSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ f s, Spec (Kraken.label! dropFlushesLabel) (DropFlushesPre rt S σ f s) (DropFlushesPost rt S σ s)

end

/-! ## The run's blocks -/

/-- A side's rows. -/
def fs (f : FlushesRs) (x : Bool) : List (List FormRs) := cond x f.pull f.push
@[inherit_doc fs] def sh (s : FlushesShape) (x : Bool) : FormssShape := cond x s.pull s.push

/-- The blocks that are left before row `i` of side `x`. -/
def left (s : FlushesShape) (x : Bool) (i : Nat) : List (BitVec 64 × Nat) :=
  (sh s x).buf.block 24 ++ ((sh s x).rows.drop i).flatMap FormsShape.blocks ++ cond x [] s.pull.blocks

/-- The blocks with their bytes at the start. -/
def txtOf (m0 : MachineData) (L : List (BitVec 64 × Nat)) : List (BitVec 64 × List UInt8) :=
  L.map fun b => (b.1, NativeRustcX64.bytesOf m0.dmem b.1 b.2)

theorem left_sub (s : FlushesShape) (x : Bool) (i : Nat) : (left s x i).Sublist s.blocks := by
  cases x
  · exact ((List.Sublist.refl _).append ((List.drop_sublist _ _).flatMap _)).append (List.Sublist.refl _)
  · show (_ ++ []).Sublist _
    rw [List.append_nil]
    exact ((List.Sublist.refl _).append ((List.drop_sublist _ _).flatMap _)).trans (List.sublist_append_right _ _)

theorem left_succ {s : FlushesShape} {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length) (b : BitVec 64 × Nat) :
    b ∈ left s x i ↔ b ∈ (sh s x).rows[i].forms.flatMap formBlocks ∨
      b ∈ (sh s x).rows[i].buf.block 24 ++ left s x (i + 1) := by
  unfold left
  rw [List.drop_eq_getElem_cons hi]
  simp only [List.flatMap_cons, FormsShape.blocks, List.mem_append]
  tauto

theorem row_nodup {s : FlushesShape} {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length) (hn : s.blocks.Nodup) :
    (∀ b ∈ (sh s x).rows[i].forms.flatMap formBlocks, b ∉ (sh s x).rows[i].buf.block 24 ++ left s x (i + 1)) ∧
      ∀ b ∈ (sh s x).rows[i].buf.block 24, b ∉ left s x (i + 1) := by
  have h := (left_sub s x i).nodup hn
  unfold left at h ⊢
  rw [List.drop_eq_getElem_cons hi] at h
  simp only [List.flatMap_cons, FormsShape.blocks, List.nodup_append, List.mem_append] at h ⊢
  constructor
  · rintro b hb (hc | (hc | hc) | hc)
    · exact h.1.2.1.1.2.2 b hc b hb rfl
    · exact h.1.2.2 b hc b (.inl (.inr hb)) rfl
    · exact h.1.2.1.2.2 b (.inr hb) b hc rfl
    · exact h.2.2 b (.inr (.inl (.inr hb))) b hc rfl
  · rintro b hb ((hc | hc) | hc)
    · exact h.1.2.2 b hc b (.inl (.inl hb)) rfl
    · exact h.1.2.1.2.2 b (.inl hb) b hc rfl
    · exact h.2.2 b (.inr (.inl (.inl hb))) b hc rfl

theorem block_of {b : Buf} {n size : Nat} (h : n ≤ b.cap) (hn : 0 < n) : b.block size = [(b.ptr, size * b.cap)] := by
  unfold Buf.block
  rw [ite_eq_right (by omega)]

theorem site_ok : site.Ok := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem site_pos : ∀ x ∈ site.labT, 0 < x.2 := by decide

/-! ## The proof -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sd Sr : Nat} {σ0 σ : RtState} {f : FlushesRs} {s : FlushesShape}
  {m0 d : MachineData} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}

theorem start_ok (h : DropFlushesPre rt (S + 64) σ0 f s m0) : StartOk site rt S σ0 m0 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := h.rt
  have hb : (site.base m0).toNat = (rspOf m0).toNat - 64 := Fragment.sub_toNat (by omega)
  have hs : (rspOf m0 - BitVec.ofNat 64 (S + 64)).toNat = (rspOf m0).toNat - (S + 64) := Fragment.sub_toNat h1
  have hsz : site.size = 72 := rfl
  refine ⟨⟨h4, h5, h7⟩, h.df, (show S + 64 ≤ _ from h1), by rw [hb, hsz]; omega, fun q hq => ?_, fun r hr => absurd hr List.not_mem_nil⟩
  have hq' : scratchRet m0 (S + 64) q := by
    obtain ⟨h9, h10⟩ := hq
    rw [hb] at h9 h10
    rw [hsz] at h10
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hs]; omega), hs]
    omega
  refine ⟨⟨?_, h6 q hq', h.stk q hq'⟩, fun l hl i hi he => h8 l hl i hi (he ▸ hq')⟩
  obtain ⟨i, hi, rfl⟩ := exists_off (b := (_, _)) hq'
  exact h3 i hi

/-- The run of the function: it holds the blocks `L` of the `Flushes`, as they were. -/
abbrev RunL (rt : Runtime) (S : Nat) (σ0 : RtState) (s : FlushesShape) (m0 : MachineData)
    (L : List (BitVec 64 × Nat)) (σ : RtState) (d : MachineData) : Prop :=
  Run site rt S σ0 m0 s.blocks L (txtOf m0 L) σ d

omit [Host] in
theorem txtOf_sub {L L' : List (BitVec 64 × Nat)} (h : ∀ b ∈ L', b ∈ L) :
    ∀ t ∈ txtOf m0 L', t ∈ txtOf m0 L ∧ ∃ x ∈ L', TxtIn t x := fun t ht => by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
  exact ⟨List.mem_map.mpr ⟨b, h b hb, rfl⟩, b, hb, .self b _ (by simp [NativeRustcX64.bytesOf])⟩

/-- The blocks that are left are as at the start. -/
theorem RunL.agree (h : RunL rt S σ0 s m0 L σ d) (h0 : StartOk site rt S σ0 m0) (hL : ∀ b ∈ L, b ∈ σ0.live) :
    Agree m0.dmem d.dmem L := fun p ⟨b, hb, hp⟩ => by
  obtain ⟨i, hi, rfl⟩ := exists_off hp
  have h1 := (h.heap.txt _ (List.mem_map.mpr ⟨b, hb, rfl⟩)).2 i (by simpa [NativeRustcX64.bytesOf] using hi)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((h0.rt.2.1.2.2 b (hL b hb)).1 i hi)
  rw [h1]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [hy, Option.getD_some]

/-- The `Flushes`' header is the caller's data. -/
theorem hdr_data (h : DropFlushesPre rt (S + 64) σ0 f s m0) : Data site S σ0 m0 (reg m0 .rdi) 48 := by
  have h0 := start_ok h
  have hv := h.at_
  refine ⟨by decide, h.noWrap, fun q hq => ⟨⟨?_, (h.hdr q hq).1, (h.hdr q hq).2.1⟩, fun hf => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := exists_off (b := (reg m0 .rdi, 48)) hq
    have key : ∀ {o v : Nat}, UsizeAt m0.dmem (off (reg m0 .rdi) o) v → o ≤ i → i < o + 8 →
        (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := fun {o v} hu h1 h2 => by
      have := bytes_of_usizeAt hu (i - o) (by omega)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show o + (i - o) = i by omega] at this
      rw [this]
      rfl
    have key' : ∀ {o v : Nat}, UsizeAt m0.dmem (off (off (reg m0 .rdi) 24) o) v → 24 + o ≤ i → i < 24 + o + 8 →
        (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := fun {o v} hu h1 h2 => by
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hu
      exact key hu h1 h2
    obtain ⟨⟨⟨a0, a1, a2, -⟩, -⟩, ⟨⟨b0, b1, b2, -⟩, -⟩⟩ := hv
    have hz : ∀ a : BitVec 64, off a 0 = a := fun a => BitVec.add_zero a
    rcases Nat.lt_or_ge i 8 with h1 | h1
    · exact key (o := 0) (by rw [hz]; exact a0) (by omega) (by omega)
    rcases Nat.lt_or_ge i 16 with h2 | h2
    · exact key a1 h1 (by omega)
    rcases Nat.lt_or_ge i 24 with h3 | h3
    · exact key a2 h2 (by omega)
    rcases Nat.lt_or_ge i 32 with h4 | h4
    · exact key (o := 24) b0 h3 (by omega)
    rcases Nat.lt_or_ge i 40 with h5 | h5
    · exact key' b1 (by omega) (by omega)
    · exact key' b2 (by omega) (by omega)
  · refine (h.hdr q hq).2.2 ?_
    have h1 := h0.low
    have h2 := h0.base_toNat
    have h3 := h0.top
    have hs : (rspOf m0 - BitVec.ofNat 64 (S + 64)).toNat = (rspOf m0).toNat - (S + 64) := Fragment.sub_toNat h1
    have e1 : site.fsz = 64 := rfl
    have e2 : site.size = 72 := rfl
    obtain ⟨h4, h5⟩ := hf
    unfold scratchRet
    rw [NativeRustcX64.Sym.inRange_iff (by rw [hs]; omega), hs]
    omega

/-- The header is as at the start. -/
theorem RunL.hdr (h : RunL rt S σ0 s m0 L σ d) (hp : DropFlushesPre rt (S + 64) σ0 f s m0) :
    Same m0.dmem d.dmem (reg m0 .rdi) (reg m0 .rdi) 48 := fun _ hi =>
  have hd := (hdr_data hp).2.2 _ (inRange_lt hi)
  h.far_same hd.1 fun hq => hd.2 hq.1

/-- **The start of a turn**: at the head of the loop over side `x`, before row `i`. -/
structure Turn (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (s : FlushesShape) (m0 : MachineData)
    (x : Bool) (i : Nat) (g : Nat → BitVec 64) (σ : RtState) (st : MachineState) : Prop where
  at_ : AtC site k m0 (cH x) g st
  run : RunL rt S σ0 s m0 (left s x i) σ st.data
  hdr : g 30 = reg m0 .rdi
  buf : g 31 = (sh s x).buf.ptr
  row : g 32 = off (sh s x).buf.ptr (24 * i)
  cnt : g 33 = BitVec.ofNat 64 ((sh s x).rows.length - i)

/-- A side of the `Flushes` at the start. -/
theorem side (h : DropFlushesPre rt S σ0 f s m0) (x : Bool) :
    FormssAt m0.dmem (off (reg m0 .rdi) (vo x)) (fs f x) (sh s x) ∧ 0 < (fs f x).length ∧
      ∀ r ∈ fs f x, 0 < r.length := by
  have hz : ∀ a : BitVec 64, off a 0 = a := fun a => BitVec.add_zero a
  cases x
  · refine ⟨by show FormssAt _ (off _ 0) _ _; rw [hz]; exact h.at_.1, List.length_pos_iff.mpr h.rows.1, fun r hr =>
      List.length_pos_iff.mpr (h.rows.2.2 r (List.mem_append_left _ hr))⟩
  · exact ⟨h.at_.2, List.length_pos_iff.mpr h.rows.2.1, fun r hr =>
      List.length_pos_iff.mpr (h.rows.2.2 r (List.mem_append_right _ hr))⟩

theorem left_live (h : DropFlushesPre rt S σ0 f s m0) {x : Bool} {i : Nat} : ∀ b ∈ left s x i, b ∈ σ0.live :=
  fun b hb => h.live b ((left_sub s x i).subset hb)

/-- The outer buffer is a block. -/
theorem buf_block (h : DropFlushesPre rt S σ0 f s m0) (x : Bool) :
    (sh s x).buf.block 24 = [((sh s x).buf.ptr, 24 * (sh s x).buf.cap)] :=
  block_of (side h x).1.1.2.2.2.1 (side h x).2.1

/-- A row's header lies in the outer buffer. -/
theorem row_live (h : DropFlushesPre rt S σ0 f s m0) {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length)
    (hb : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∈ σ.live) : InLive σ (off (sh s x).buf.ptr (24 * i)) 24 := by
  have h1 := (side h x).1
  have h2 := h1.1.2.2.2.1
  have h3 := h1.2.1
  exact ⟨by decide, _, hb, 24 * i, rfl, by simp only; omega⟩

/-- The regions of a cut in a turn. -/
theorem turn_pieces (h : DropFlushesPre rt (S + 64) σ0 f s m0) (hr : RunL rt S σ0 s m0 L σ d) {ro : List Nat}
    (hro : 2 ∈ ro) (hg : g 30 = reg m0 .rdi) (hl : InLive σ (g 32) 24) :
    Pieces site S σ0 m0 σ g [(30, 48), (32, 24)] ro := by
  have hd := hdr_data h
  rw [← hg] at hd
  refine ⟨fun i r hi => ?_, List.pairwise_pair.mpr
    (hl.apart hr hd.1 hd.2.1 fun q hq => (hr.far (hd.2.2 q hq).1).2.2).symm⟩
  match i, hi with
  | 0, hi => cases hi; exact .inr ⟨hd, hro⟩
  | 1, hi => cases hi; exact .inl hl
  | _ + 2, hi => simp at hi

/-- The one region of a cut between two turns. -/
theorem hdr_piece (h : DropFlushesPre rt (S + 64) σ0 f s m0) {ro : List Nat} (hro : 2 ∈ ro)
    (hg : g 30 = reg m0 .rdi) : Pieces site S σ0 m0 σ g [(30, 48)] ro := by
  have hd := hdr_data h
  rw [← hg] at hd
  refine ⟨fun i r hi => ?_, List.pairwise_singleton _ _⟩
  match i, hi with
  | 0, hi => cases hi; exact .inr ⟨hd, hro⟩
  | _ + 1, hi => simp at hi

omit [Host] in
theorem cH_is (x : Bool) : site.IsCut (cH x) [(30, 48), (32, 24)] := site.cut_is ..
omit [Host] in
theorem cF_is (x : Bool) : site.IsCut (cF x) [(30, 48), (32, 24)] := site.cut_is ..
omit [Host] in
theorem cN_is (x : Bool) : site.IsCut (cN x) [(30, 48)] := site.cut_is ..
omit [Host] in
theorem cM_is : site.IsCut cM [(30, 48)] := site.cut_is ..

/-- **A word of the header**, as a walk loads it. -/
theorem load_hdr {c : Cut2} (hp : DropFlushesPre rt (S + 64) σ0 f s m0) (hr : RunL rt S σ0 s m0 L σ d)
    (hc : (c.envAt k g d).regions[2]? = some (reg m0 .rdi, 48)) {o v : Nat} (ho : o + 8 ≤ 48)
    (hu : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) : (c.envAt k g d).load 2 o 8 = BitVec.ofNat 64 v :=
  load_eq hc (bytes_of_usizeAt (UsizeAt.move hu ((hr.hdr hp).sub ho)))

/-- **A word of a row's header**, as a walk loads it. -/
theorem load_row {c : Cut2} (hag : Agree m0.dmem d.dmem L) {b : Buf} {i n : Nat} (hb : ∀ y ∈ b.block 24, y ∈ L)
    (hin : i < n) (hn : n ≤ b.cap) (hc : (c.envAt k g d).regions[3]? = some (off b.ptr (24 * i), 24)) {o v : Nat}
    (ho : o + 8 ≤ 24) (hu : UsizeAt m0.dmem (off (off b.ptr (24 * i)) o) v) :
    (c.envAt k g d).load 3 o 8 = BitVec.ofNat 64 v := by
  refine load_eq hc (bytes_of_usizeAt (UsizeAt.move hu fun j hj => ?_))
  have := Buf.inElem (b := b) (size := 24) (len := n) (i := i) (j := o + j) hn hin (by omega)
  rw [show off (off b.ptr (24 * i)) o + BitVec.ofNat 64 j = off (off b.ptr (24 * i)) (o + j) by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
  exact (hag.mono hb) _ this

/-! ### A turn -/

section
variable (hp : NativeRustcX64.Placed code k) (h : DropFlushesPre rt (S + 64) σ0 f s m0)
include hp h

omit hp in
/-- Row `i`: its forms, its buffer as a block, and the buffer among the blocks that are left. -/
theorem row_facts {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length) :
    ∃ hi' : i < (fs f x).length, FormsAt m0.dmem (off (sh s x).buf.ptr (24 * i)) (fs f x)[i] (sh s x).rows[i] ∧
      0 < (fs f x)[i].length ∧ (fs f x)[i].length ≤ (sh s x).rows[i].buf.cap ∧
      (sh s x).rows[i].buf.block 24 = [((sh s x).rows[i].buf.ptr, 24 * (sh s x).rows[i].buf.cap)] := by
  obtain ⟨h1, h2, h3⟩ := side h x
  have hi' : i < (fs f x).length := by rw [← h1.2.1]; exact hi
  have h4 := h1.2.2 i hi' hi
  exact ⟨hi', h4, h3 _ (List.getElem_mem hi'), h4.1.2.2.2.1, block_of h4.1.2.2.2.1 (h3 _ (List.getElem_mem hi'))⟩

omit hp in
theorem regions_keep {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length) (hg : g 30 = reg m0 .rdi)
    (h2 : g 32 = off (sh s x).buf.ptr (24 * i)) {bs : List (BitVec 64 × Nat)}
    (hl : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∈ σ.live) (hb : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∉ bs) :
    Keeps site S σ0 m0 σ bs g [(30, 48), (32, 24)] := by
  have h1 := (side h x).1
  have hc := h1.1.2.2.2.1
  have hr := h1.2.1
  intro r hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · exact .inr (by show Data _ _ _ _ (g 30) 48; rw [hg]; exact hdr_data h)
  · refine .inl ⟨_, hl, hb, fun j hj => ?_⟩
    show InRange _ _ (g 32 + _)
    rw [h2, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt (by simp only at hj ⊢; omega)

/-- **The precondition of the drop of a row's forms.** -/
theorem forms_pre {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length) (hi' : i < (fs f x).length)
    (hr : RunL rt S σ0 s m0 (left s x i) σ d) (hc : CallAt site S Sd m0 d)
    (hdi : reg d .rdi = (sh s x).rows[i].buf.ptr) (hsi : reg d .rsi = BitVec.ofNat 64 (fs f x)[i].length) :
    DropFormsPre rt Sd σ (fs f x)[i] (sh s x).rows[i].forms d := by
  have h0 := start_ok h
  obtain ⟨_, hF, hpos, hcap, hblk⟩ := row_facts h hi
  have hag := hr.agree h0 (left_live h)
  have hbig := hF.1.2.2.2.2.1
  have hmem : ∀ b ∈ (sh s x).rows[i].blocks, b ∈ left s x i := fun b hb => by
    rw [left_succ hi]
    exact (List.mem_append.mp hb).symm.imp id fun hb => List.mem_append_left _ hb
  have hbuf : ((sh s x).rows[i].buf.ptr, 24 * (sh s x).rows[i].buf.cap) ∈ (sh s x).rows[i].blocks :=
    List.mem_append_left _ (by rw [hblk]; exact List.mem_singleton_self _)
  have hform : ∀ b ∈ (sh s x).rows[i].forms.flatMap formBlocks, b ∈ (sh s x).rows[i].blocks := fun b hb =>
    List.mem_append_right _ hb
  have hlv : ∀ b ∈ (sh s x).rows[i].blocks, b ∈ σ.live := fun b hb => hr.heap.mem_live (hmem b hb)
  have hla := hr.heap.rtAt.2.1
  have hbl := hla.2.2 _ (hlv _ hbuf)
  have hsub : ∀ q, InRange (sh s x).rows[i].buf.ptr (24 * (fs f x)[i].length) q →
      InRange (sh s x).rows[i].buf.ptr (24 * (sh s x).rows[i].buf.cap) q := fun q hq =>
    Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ hcap)
  have hnw : NoWrap (sh s x).rows[i].buf.ptr (24 * (fs f x)[i].length) := by
    have := hbl.2.1
    unfold NoWrap at this ⊢
    simp only at this
    omega
  have hstk : NoWrap (rspOf d - BitVec.ofNat 64 Sd) (Sd + 8) := by
    have h1 := hc.low
    have h2 := hc.top
    unfold NoWrap
    rw [Fragment.sub_toNat h1]
    omega
  unfold DropFormsPre
  simp only
  rw [hdi]
  refine ⟨hr.pre h0 hc, hr.df, ?_, hF.2.1, fun j hj hj' => ?_, fun b hb => ?_, fun q hq => ?_, fun r hr' => ?_, ?_⟩
  · rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · refine (hF.2.2 j hj hj').move (Same.of_agree (hag.mono hmem) fun t ht => ?_) (hag.mono fun b hb => hmem b
      (hform b (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj', hb⟩)))
    exact (Buf.inElem (b := (sh s x).rows[i].buf) hcap hj ht).imp fun r hr => ⟨List.mem_append_left _ hr.1, hr.2⟩
  · have := hla.2.2 b (hlv b (hform b hb))
    exact ⟨hlv b (hform b hb), this.1, this.2.1⟩
  · obtain ⟨r, hr', hq⟩ := hq
    obtain rfl := List.mem_singleton.mp hr'
    obtain ⟨j, hj, rfl⟩ := exists_off (b := (_, _)) (hsub q hq)
    exact hla.1 _ (hlv _ hbuf) j hj
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at hr'
    rcases hr' with rfl | rfl | hr'
    · exact hnw
    · exact hstk
    · exact (hla.2.2 r (hlv r (hform r hr'))).2.1
  · have hoff : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬InRange (rspOf d - BitVec.ofNat 64 Sd) (Sd + 8) q :=
      fun b hb q hq hs => by
      obtain ⟨j, hj, rfl⟩ := exists_off hq
      exact hr.off_stack h0 hc hb hj hs
    refine List.pairwise_cons.mpr ⟨fun r hr' => ?_, List.pairwise_cons.mpr ⟨fun r hr' => ?_, ?_⟩⟩
    · simp only [List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · exact Fragment.apart_of_disjoint (by omega) (by omega) hnw hstk fun q hq => hoff _ (hlv _ hbuf) q (hsub q hq)
      · have h1 := hla.2.2 r (hlv r (hform r hr'))
        refine Fragment.apart_of_disjoint (by omega) h1.2.2.2.2.1 hnw h1.2.1 fun q hq hq' => ?_
        refine hr.heap.off_block (hlv _ hbuf) (hlv r (hform r hr')) (fun he => ?_) (hsub q hq) hq'
        have := (row_nodup hi h.nodup).1 r hr'
        rw [hblk] at this
        exact this (List.mem_append_left _ (he ▸ List.mem_singleton_self _))
    · have h1 := hla.2.2 r (hlv r (hform r hr'))
      exact (Fragment.apart_of_disjoint h1.2.2.2.2.1 (by omega) h1.2.1 hstk (hoff r (hlv r (hform r hr')))).symm
    · have hnd : ((sh s x).rows[i].forms.flatMap formBlocks).Nodup := by
        have := (left_sub s x i).nodup h.nodup
        unfold left at this
        rw [List.drop_eq_getElem_cons hi] at this
        simp only [List.flatMap_cons, FormsShape.blocks, List.nodup_append] at this
        exact this.1.2.1.1.2.1
      exact hnd.imp_of_mem fun ha hb hne => live_apart hla (hlv _ (hform _ ha)) (hlv _ (hform _ hb)) hne

/-- **From a loop's head to the return of the drop of the row's forms.** -/
theorem head_step (hd : DropFormsHole rt Sd) (hSd : Sd ≤ S) {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length)
    (hT : Turn k rt S σ0 s m0 x i g σ st) {R : MachineState → Prop} (cont : ∀ st2 σ' g', AtC site k m0 (cF x) g' st2 →
      RunL rt S σ0 s m0 ((sh s x).rows[i].buf.block 24 ++ left s x (i + 1)) σ' st2.data → (∀ j < 34, g' j = g j) →
      g' 35 = (sh s x).rows[i].buf.ptr → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have h0 := start_ok h
  obtain ⟨hi', hF, hpos, hcap, hblk⟩ := row_facts h hi
  obtain ⟨Sy, hw, hc⟩ := head_walk x
  simp only [Bool.and_eq_true, beq_iff_eq, argOk] at hc
  obtain ⟨⟨⟨⟨hsp, hdi⟩, hsi⟩, hwr⟩, hok⟩ := hc
  have hbufL : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∈ left s x i := by
    unfold left
    rw [buf_block h x]
    simp
  have hbufN : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∉ (sh s x).rows[i].forms.flatMap formBlocks := fun hb =>
    (row_nodup hi h.nodup).1 _ hb (List.mem_append_right _ (by unfold left; rw [buf_block h x]; simp))
  have hreg : ((cH x).envAt k g st.data).regions[3]? = some (off (sh s x).buf.ptr (24 * i), 24) := by
    show some (g 32, 24) = _
    rw [hT.row]
  have hld : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt m0.dmem (off (off (sh s x).buf.ptr (24 * i)) o) v →
      ((cH x).envAt k g st.data).load 3 o 8 = BitVec.ofNat 64 v := fun ho hu =>
    load_row (hT.run.agree h0 (left_live h)) (fun y hy => by
      rw [buf_block h x] at hy
      exact List.mem_singleton.mp hy ▸ hbufL) hi (by rw [(side h x).1.2.1]; exact (side h x).1.1.2.2.2.1) hreg ho hu
  have hrow : rowPtr.eval ((cH x).envAt k g st.data) = (sh s x).rows[i].buf.ptr :=
    (hld (by decide) hF.1.2.1).trans (BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _))
  refine hT.at_.walk hp hw ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine hT.at_.release site_ok h0 hSd (cH_is x) (cF_is x) hT.run hm hsp hwr hpc
    (hd σ (fs f x)[i] (sh s x).rows[i].forms) (fun h1 hca => forms_pre hp h hi hi' h1 hca
      ((hm.regs _ _ hdi).trans hrow) ((hm.regs _ _ hsi).trans (hld (by decide) hF.1.2.2.1)))
    (left_succ hi) (row_nodup hi h.nodup).1 (txtOf_sub fun b hb => (left_succ hi b).mpr (.inr hb))
    (regions_keep h hi hT.hdr hT.row (hT.run.heap.mem_live hbufL) hbufN) hok fun st2 σ' hA hr => cont st2 σ' _ hA hr
      (fun j hj => ?_) ?_
  · show (sv [(35, rowPtr)] j).eval _ = _
    unfold sv
    rw [List.lookup_cons, beq_false_of_ne (by omega : j ≠ 35)]
    rfl
  · exact hrow

/-- **The `free` of the row's buffer.** -/
theorem row_free (hf : FreeSpec rt Sr) (hSr : Sr ≤ S) {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length)
    (hA : AtC site k m0 (cF x) g st)
    (hr : RunL rt S σ0 s m0 ((sh s x).rows[i].buf.block 24 ++ left s x (i + 1)) σ st.data) (hg : g 30 = reg m0 .rdi)
    (h2 : g 32 = off (sh s x).buf.ptr (24 * i)) (h5 : g 35 = (sh s x).rows[i].buf.ptr) {R : MachineState → Prop}
    (cont : ∀ st2 σ' g', AtC site k m0 (cN x) g' st2 → RunL rt S σ0 s m0 (left s x (i + 1)) σ' st2.data →
      (∀ j < 34, g' j = g j) → g' 36 = off (sh s x).buf.ptr (24 * i) → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have h0 := start_ok h
  obtain ⟨hi', hF, hpos, hcap, hblk⟩ := row_facts h hi
  have hnd := (row_nodup hi h.nodup).2
  rw [hblk] at hr hnd
  have hbufL : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∈ left s x (i + 1) := by
    unfold left
    rw [buf_block h x]
    simp
  have hreg : ((cF x).envAt k g st.data).regions[3]? = some (off (sh s x).buf.ptr (24 * i), 24) := by
    show some (g 32, 24) = _
    rw [h2]
  have hsubL : ∀ b ∈ ((sh s x).rows[i].buf.ptr, 24 * (sh s x).rows[i].buf.cap) :: left s x (i + 1), b ∈ σ0.live :=
    fun b hb => by
    refine left_live h (x := x) (i := i) b ((left_succ hi b).mpr (.inr ?_))
    rw [hblk]
    exact hb
  have hbig := hF.1.2.2.2.2.1
  obtain ⟨lv, hw, hret, hc⟩ := forms_walk x
  refine hA.cases hp hw (retsOk_ret hret) [(.cmp .eq .W64 rowCap (.lit 0), true)] (fun c hc => ?_)
    fun lf hlf hnb st1 ⟨hm, _, hpc⟩ => ?_
  · obtain rfl := List.mem_singleton.mp hc
    show SBool.eval _ _ ≠ true
    rw [eval_eq, show rowCap.eval ((cF x).envAt k g st.data) = _ from load_row (hr.agree h0 hsubL) (fun y hy => by
      rw [buf_block h x] at hy
      exact List.mem_singleton.mp hy ▸ List.mem_cons_of_mem _ hbufL) hi
      (by rw [(side h x).1.2.1]; exact (side h x).1.1.2.2.2.1) hreg (o := 0) (by decide)
      (by rw [show off (off (sh s x).buf.ptr (24 * i)) 0 = _ from BitVec.add_zero _]; exact hF.1.1)]
    simp only [ne_eq, decide_eq_true_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  have hlc := List.all_eq_true.mp hc lf hlf
  rw [Bool.or_eq_true, List.contains_iff_mem] at hlc
  have hlc := hlc.resolve_left (hnb _ (List.mem_singleton_self _))
  simp only [Bool.and_eq_true, beq_iff_eq, argOk] at hlc
  obtain ⟨⟨⟨hstop, hsp, hdi⟩, hwr⟩, hok⟩ := hlc
  rw [hstop] at hpc
  refine hA.free site_ok h0 hSr hf (cF_is x) (cN_is x) hr hm hsp hwr hpc
    (b := ((sh s x).rows[i].buf.ptr, 24 * (sh s x).rows[i].buf.cap)) ((hm.regs _ _ hdi).trans h5)
    (fun b => List.mem_cons) (hnd _ (List.mem_singleton_self _)) (txtOf_sub fun b hb => List.mem_cons_of_mem _ hb)
    (regions_keep h hi hg h2 (hr.heap.mem_live (List.mem_cons_of_mem _ hbufL)) fun hb => ?_) hok
    fun st2 σ' hA hr => cont st2 σ' _ hA hr (fun j hj => ?_) ?_
  · exact hnd _ (List.mem_singleton_self _) (List.mem_singleton.mp hb ▸ hbufL)
  · show (sv [(36, .ptr 3 0)] j).eval _ = _
    unfold sv
    rw [List.lookup_cons, beq_false_of_ne (by omega : j ≠ 36)]
    rfl
  · show ((cF x).envAt k g st.data).base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hreg]
    exact BitVec.add_zero _

omit hp h [Host] in
/-- The number of rows that are left is `1` exactly after the last one. -/
theorem last_iff {n i : Nat} (hi : i < n) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (n - i)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - (i + 1)) := by
  have h1 : BitVec.ofNat 64 (n - i) = BitVec.ofNat 64 (n - (i + 1)) + BitVec.ofNat 64 1 := by
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  show ext .W64 (low .W64 _ - low .W64 _) = _
  rw [low_W64, low_W64, ext_W64]
  show BitVec.ofNat 64 (n - i) - BitVec.ofNat 64 1 = _
  rw [h1, BitVec.add_sub_cancel]

/-- The end of the loop over the pushes, and of the function. -/
def Done (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (s : FlushesShape) (m0 : MachineData) :
    Bool → MachineState → Prop
  | false, st => ∃ σ g, AtC site k m0 cM g st ∧ RunL rt S σ0 s m0 s.pull.blocks σ st.data ∧ g 30 = reg m0 .rdi
  | true, st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropFlushesPost rt (S + 64) σ0 s m0 st.data

/-- **After a row**: the next turn, or the `free` of the outer buffer. -/
theorem next_step (hf : FreeSpec rt Sr) (hSr : Sr ≤ S) {x : Bool} {i : Nat} (hi : i < (sh s x).rows.length)
    (hA : AtC site k m0 (cN x) g st) (hr : RunL rt S σ0 s m0 (left s x (i + 1)) σ st.data) (hg : g 30 = reg m0 .rdi)
    (h1 : g 31 = (sh s x).buf.ptr) (h3 : g 33 = BitVec.ofNat 64 ((sh s x).rows.length - i))
    (h6 : g 36 = off (sh s x).buf.ptr (24 * i)) : Eventually (step1 Host.exe) (fun st2 =>
      (i + 1 < (sh s x).rows.length ∧ ∃ σ' g', Turn k rt S σ0 s m0 x (i + 1) g' σ' st2) ∨ Done k rt S σ0 s m0 x st2)
      st := by
  have h0 := start_ok h
  have hbufL : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∈ left s x (i + 1) := by
    unfold left
    rw [buf_block h x]
    simp
  obtain ⟨hv, hpos, -⟩ := side h x
  have hcap := hv.1.2.2.2.1
  have hlen := hv.2.1
  have hbig := hv.1.2.2.2.2.1
  have hreg : ((cN x).envAt k g st.data).regions[2]? = some (reg m0 .rdi, 48) := by
    show some (g 30, 48) = _
    rw [hg]
  have hcnt : (Sym.bin .sub .W64 (.var 33) (.lit 1)).eval ((cN x).envAt k g st.data) =
      BitVec.ofNat 64 ((sh s x).rows.length - (i + 1)) := by
    show BinOp.apply .sub .W64 (g 33) (BitVec.ofNat 64 1) = _
    rw [h3]
    exact last_iff hi
  have hlast : ∀ y, lastC.eval ((cN x).envAt k g st.data) = y → (y = true ↔ i + 1 = (sh s x).rows.length) := by
    rintro y rfl
    unfold lastC
    rw [eval_eq, hcnt, decide_eq_true_eq]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      omega
    · intro he
      rw [he, Nat.sub_self]
  obtain ⟨lv, hw, hret, hc⟩ := next_walk x
  refine hA.cases hp hw (retsOk_ret hret) [(.cmp .eq .W64 (.load 2 (vo x) 8) (.lit 0), true)] (fun c hc => ?_)
    fun lf hlf hnb st1 ⟨hm, hco, hpc⟩ => ?_
  · obtain rfl := List.mem_singleton.mp hc
    show SBool.eval _ _ ≠ true
    rw [eval_eq, show (Sym.load 2 (vo x) 8).eval ((cN x).envAt k g st.data) = _ from
      load_hdr h hr hreg (by cases x <;> decide) hv.1.1]
    simp only [ne_eq, decide_eq_true_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  have hlc := List.all_eq_true.mp hc lf hlf
  rw [Bool.or_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hlc
  rcases hlc with (hlc | hlc) | hlc
  · exact absurd hlc (hnb _ (List.mem_singleton_self _))
  · -- the next row
    simp only [Bool.and_eq_true, List.contains_iff_mem, headOk, beq_iff_eq] at hlc
    obtain ⟨hl, ⟨hstop, hsig⟩, hok⟩ := hlc
    have hne : i + 1 < (sh s x).rows.length := by
      have := (hlast _ (condsOk_mem hco hl)).not.mp (by decide)
      omega
    rw [hstop] at hpc
    have hwr : writesWithin lf.S (limF site) = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hr1 := hr.leaf site_ok h0 hA (cN_is x) hm (limF_ok _) hwr
    have e32 : gOf sigN ((cN x).envAt k g st.data) 32 = off (sh s x).buf.ptr (24 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 36) (BitVec.ofNat 64 24) = _
      rw [h6]
      show ext .W64 (low .W64 _ + low .W64 _) = _
      rw [low_W64, low_W64, ext_W64, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    refine .done _ (.inl ⟨hne, σ, _, edge site_ok h0 site_pos hA (cN_is x) (cH_is x) hm hpc
      (by rw [hsig, hok]; rfl) hr1 (turn_pieces h hr1 (List.mem_append_right _ (List.mem_singleton_self _))
        (show gOf sigN ((cN x).envAt k g st.data) 30 = _ from hg) ?_), hr1, hg, h1, e32, hcnt⟩)
    rw [e32]
    exact row_live h hne (hr1.heap.mem_live hbufL)
  · -- the outer buffer
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hlc
    obtain ⟨⟨⟨hl, hdi⟩, hwr⟩, hx⟩ := hlc
    have he : i + 1 = (sh s x).rows.length := (hlast _ (condsOk_mem hco hl)).mp rfl
    have hdi1 : reg st1.data .rdi = (sh s x).buf.ptr := (hm.regs _ _ hdi).trans h1
    have hrest : ∀ b, b ∈ left s x (i + 1) ↔ b = ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∨
        b ∈ cond x [] s.pull.blocks := fun b => by
      unfold left
      rw [he, List.drop_length, buf_block h x]
      simp
    have hnb : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∉ cond x [] s.pull.blocks := fun hb => by
      have := (left_sub s x (i + 1)).nodup h.nodup
      unfold left at this
      rw [buf_block h x, List.append_assoc] at this
      exact (List.nodup_cons.mp this).1 (List.mem_append.mpr (.inr hb))
    cases x with
    | false =>
      simp only [Bool.cond_false, Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨hstop, hsp⟩, hok⟩ := hx
      rw [hstop] at hpc
      refine hA.free site_ok h0 hSr hf (cN_is false) cM_is hr hm hsp hwr hpc
        (b := ((sh s false).buf.ptr, 24 * (sh s false).buf.cap)) hdi1 hrest hnb
        (txtOf_sub fun b hb => (hrest b).mpr (.inr hb)) (fun r hr' => .inr ?_) hok fun st2 σ' hA hr =>
          .done _ (.inr ⟨σ', _, hA, hr, hg⟩)
      obtain rfl := List.mem_singleton.mp hr'
      show Data _ _ _ _ (g 30) 48
      rw [hg]
      exact hdr_data h
    | true =>
      simp only [Bool.cond_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hx
      obtain ⟨⟨hstop, hsp⟩, hsv⟩ := hx
      rw [hstop] at hpc
      have hr1 := hr.leaf site_ok h0 hA (cN_is true) hm (limF_ok _) hwr
      have hlow := h0.low
      have hbase := h0.base_toNat
      have e1 : site.fsz = 64 := rfl
      have hrsp : rspOf st1.data = rspOf m0 := by
        rw [hA.rsp site_ok (cN_is true) hm (o := 64) hsp]
        exact BitVec.sub_add_cancel _ _
      have hsr : (rspOf m0 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - Sr := Fragment.sub_toNat (by omega)
      have hlt := h.rt.1.2.1
      have hin : ∀ q, scratch st1.data Sr q → (rspOf m0).toNat ≤ q.toNat + Sr ∧ q.toNat < (rspOf m0).toNat :=
        fun q hq => by
        unfold scratch at hq
        rw [hrsp, NativeRustcX64.Sym.inRange_iff (by rw [hsr]; omega), hsr] at hq
        omega
      have e2 : site.size = 72 := rfl
      have hca : CallAt site S Sr m0 st1.data := by
        refine ⟨by rw [hrsp]; omega, by rw [hrsp]; exact hlt, fun q hq => ?_, fun q hq => ?_⟩
        · have := hin q hq
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rcases Nat.lt_or_ge q.toNat ((site.base m0).toNat + 8) with h8 | h8
          · exact .inl h8
          · exact .inr ⟨(8, 64), List.mem_singleton_self _, h8, by omega⟩
        · unfold scratchRet at hq
          rw [hrsp, NativeRustcX64.Sym.inRange_iff (by rw [hsr]; omega), hsr] at hq
          exact ⟨by omega, by omega⟩
      have hlv := hr1.heap.mem_live ((hrest _).mpr (.inl rfl))
      have hret : retOf st1.data = retOf m0 := by
        have hmap := h.rt.1.2.2
        rw [retOf_eq_word, retOf_eq_word, hrsp]
        refine congrArg _ (word_of_bytes fun j hj => ?_)
        have hn : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j := toNat_add_ofNat _ _ (by omega)
        have hfr : site.Frm S m0 (rspOf m0 + BitVec.ofNat 64 j) := ⟨by omega, by omega⟩
        rw [hr1.far_same (h0.stk _ hfr).1 fun hq => ?_]
        · refine get?_of_word (fun i hi => ?_) hj
          have hn' : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
          exact (h0.stk _ ⟨by omega, by omega⟩).1.1
        · rcases hq.2 with hq | ⟨r, hr', -, hq⟩
          · omega
          · obtain rfl := List.mem_singleton.mp hr'
            simp only at hq
            omega
      have hfs := free_spec (rt := rt) hf _ hlv (hr1.heap.rtAt.2.1.2.2 _ hlv).2.2.1
      have hpc' : st1 = ⟨st1.data, Kraken.Labels.label! "free"⟩ := by rw [← (hpc : st1.pc = _)]
      rw [hpc']
      refine Eventually.mono (hfs st1.data ⟨hr1.freePre h0 hca hdi1 hlv, hr1.df, hdi1⟩)
        fun st2 ⟨hp2, hs2, σ', p1, p2, p3, p4⟩ => .inr ⟨hp2.trans hret, by rw [hs2, hrsp], ?_⟩
      obtain ⟨-, q2⟩ := hr1.release (new' := []) (txt' := []) h0 hca p1 p2 p4 p3
        (fun b => by rw [hrest, List.mem_singleton]; rfl) (fun _ _ => List.not_mem_nil)
        (fun _ ht => absurd ht List.not_mem_nil)
      obtain ⟨r1, r2⟩ := q2.finish h0 (by decide) (by decide) h.nodup fun r hr' => by
        rw [p1.1.1 r hr']
        have hcs : r = .rsp ∨ ∃ p ∈ saved, p.1 = r := by cases r <;> first | exact absurd hr' (by decide) | decide
        rcases hcs with rfl | ⟨p, hp', rfl⟩
        · exact hrsp
        · exact (hm.regs _ _ (hsv p hp')).trans (hA.fixed.regs p.1)
      exact ⟨σ', r1, r2, q2.df, q2.hole⟩

end

/-! ### The function -/

/-- **A loop**, from the start of a turn. -/
theorem loop_run (hp : NativeRustcX64.Placed code k) (h : DropFlushesPre rt (S + 64) σ0 f s m0)
    (hd : DropFormsHole rt Sd) (hSd : Sd ≤ S) (hf : FreeSpec rt Sr) (hSr : Sr ≤ S) (x : Bool) :
    ∀ n i, n + i = (sh s x).rows.length → 0 < n → ∀ {g σ st}, Turn k rt S σ0 s m0 x i g σ st →
      Eventually (step1 Host.exe) (Done k rt S σ0 s m0 x) st
  | 0, _, _, hn, _, _, _, _ => absurd hn (Nat.lt_irrefl 0)
  | n + 1, i, hni, _, g, σ, st, hT => by
    have hi : i < (sh s x).rows.length := by omega
    refine head_step hp h hd hSd hi hT fun st1 σ1 g1 hA1 hr1 hg1 h5 => ?_
    refine row_free hp h hf hSr hi hA1 hr1 ((hg1 30 (by decide)).trans hT.hdr) ((hg1 32 (by decide)).trans hT.row) h5
      fun st2 σ2 g2 hA2 hr2 hg2 h6 => ?_
    have hgg : ∀ j < 34, g2 j = g j := fun j hj => (hg2 j hj).trans (hg1 j hj)
    refine (next_step hp h hf hSr hi hA2 hr2 ((hgg 30 (by decide)).trans hT.hdr) ((hgg 31 (by decide)).trans hT.buf)
      ((hgg 33 (by decide)).trans hT.cnt) h6).bind fun st3 h3 => ?_
    rcases h3 with ⟨hlt, σ3, g3, hT3⟩ | h3
    · exact loop_run hp h hd hSd hf hSr x n (i + 1) (by omega) (by omega) hT3
    · exact .done _ h3

/-- **The start of a loop**, from the entry or from the end of the first loop. -/
theorem loop_start (hp : NativeRustcX64.Placed code k) (h : DropFlushesPre rt (S + 64) σ0 f s m0) (x : Bool)
    (hA : AtC site k m0 (cond x cM cE) g st) (hc : site.IsCut (cond x cM cE) [(30, 48)])
    (hr : RunL rt S σ0 s m0 (left s x 0) σ st.data) (hg : g 30 = reg m0 .rdi) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', Turn k rt S σ0 s m0 x 0 g' σ st2) st := by
  have h0 := start_ok h
  obtain ⟨hv, hpos, -⟩ := side h x
  have hlen := hv.2.1
  have hbig := hv.1.2.2.2.2.1
  have hcap := hv.1.2.2.2.1
  have hbufL : ((sh s x).buf.ptr, 24 * (sh s x).buf.cap) ∈ left s x 0 := by
    unfold left
    rw [buf_block h x]
    simp
  have hreg : ((cond x cM cE).envAt k g st.data).regions[2]? = some (reg m0 .rdi, 48) := by
    cases x <;> (show some (g 30, 48) = _; rw [hg])
  have hld : ∀ {o v : Nat}, o + 8 ≤ 24 → UsizeAt m0.dmem (off (off (reg m0 .rdi) (vo x)) o) v →
      ((cond x cM cE).envAt k g st.data).load 2 (vo x + o) 8 = BitVec.ofNat 64 v := fun {o v} ho hu =>
    load_hdr h hr hreg (by cases x <;> simp only [vo, Bool.cond_true, Bool.cond_false] <;> omega) (by
      rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hu
      exact hu)
  have hl := hld (by decide) hv.1.2.2.1
  have hb : ((cond x cM cE).envAt k g st.data).load 2 (vo x + 8) 8 = (sh s x).buf.ptr :=
    (hld (by decide) hv.1.2.1).trans (BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _))
  obtain ⟨lv, hw, hret, hck⟩ := start_walk x
  refine hA.cases hp hw (retsOk_ret hret) [lenZ x] (fun c hc => ?_) fun lf hlf hnb st1 ⟨hm, _, hpc⟩ => ?_
  · obtain rfl := List.mem_singleton.mp hc
    show SBool.eval _ _ ≠ true
    unfold lenZ
    simp only
    rw [eval_eq]
    show decide (BinOp.apply .and .W64 (Env.load _ _ _ _) (Env.load _ _ _ _) = _) ≠ true
    rw [hl]
    simp only [ne_eq, decide_eq_true_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  have hlc := List.all_eq_true.mp hck lf hlf
  rw [Bool.or_eq_true, List.contains_iff_mem] at hlc
  have hlc := hlc.resolve_left (hnb _ (List.mem_singleton_self _))
  simp only [Bool.and_eq_true, headOk, beq_iff_eq] at hlc
  obtain ⟨⟨hstop, hsig⟩, hok⟩ := hlc
  rw [hstop] at hpc
  have hwr : writesWithin lf.S (limF site) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hr1 := hr.leaf site_ok h0 hA hc hm (limF_ok _) hwr
  have e32 : gOf (sigS x) ((cond x cM cE).envAt k g st.data) 32 = off (sh s x).buf.ptr (24 * 0) :=
    hb.trans (BitVec.add_zero _).symm
  refine .done _ ⟨_, edge site_ok h0 site_pos hA hc (cH_is x) hm hpc (by rw [hsig, hok]; rfl) hr1
    (turn_pieces h hr1 (List.mem_append_right _ (List.mem_singleton_self _))
      (show gOf (sigS x) ((cond x cM cE).envAt k g st.data) 30 = _ from hg) ?_), hr1, hg, hb, e32, ?_⟩
  · rw [e32]
    exact row_live h (by omega) (hr1.heap.mem_live hbufL)
  · rw [hlen]
    exact hl

/-- **`drop_glue::<Flushes>` meets its contract.** -/
theorem dropFlushes_spec (hp : NativeRustcX64.Placed code k) (hd : DropFormsHole rt Sd) (hf : FreeSpec rt Sr)
    (hSd : Sd + 64 ≤ S) (hSr : Sr + 64 ≤ S) : DropFlushesSpec rt S := by
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 64 := ⟨S - 64, by omega⟩
  intro σ0 f s m0 h
  have h0 := start_ok h
  have hent : Kraken.label! dropFlushesLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hent]
  have hrun : RunL rt S σ0 s m0 (left s false 0) σ0 m0 := by
    have : left s false 0 = s.blocks := by
      show _ ++ _ ++ _ = _
      rw [List.drop_zero]
      rfl
    rw [this]
    exact Run.start_with h0 h.live
  let g : Nat → BitVec 64 := fun j => if j = 18 then addrOf (gotLabel "free") else if j = 30 then reg m0 .rdi else
    fixedG m0 64 j
  have hfix : Fixed m0 site.fsz g := ⟨fun r => by
    have : r.idx ≠ 18 ∧ r.idx ≠ 30 := by cases r <;> decide
    show (if _ then _ else if _ then _ else _) = _
    rw [ite_eq_right this.1, ite_eq_right this.2]
    exact fixedG_reg m0 64 r, rfl, BitVec.sub_add_cancel _ _⟩
  have hst : Stat site m0 g := ⟨rfl, fun x hx => by
    obtain rfl := List.mem_singleton.mp (show x ∈ [((gotLabel "free", 8), 0)] from hx)
    rfl⟩
  have hA : AtC site k m0 cE g ⟨m0, Host.addrOf (k + 0)⟩ :=
    mkAt site_ok h0 site_pos hrun hfix hst (hdr_piece h (List.mem_append_right _ (List.mem_singleton_self _)) rfl)
      (BitVec.sub_add_cancel _ _).symm (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (BitVec.add_zero _).symm
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact (hfix.regs q.1).symm) fun w hw => absurd hw List.not_mem_nil
  have hpos : ∀ x, 0 < (sh s x).rows.length := fun x => by rw [(side h x).1.2.1]; exact (side h x).2.1
  refine (loop_start hp h false hA (site.cut_is ..) hrun rfl).bind fun st1 ⟨g1, hT1⟩ => ?_
  refine (loop_run hp h hd (by omega) hf (by omega) false _ 0 rfl (hpos false) hT1).bind
    fun st2 ⟨σ2, g2, hA2, hr2, hg2⟩ => ?_
  have hr2' : RunL rt S σ0 s m0 (left s true 0) σ2 st2.data := by
    have : left s true 0 = s.pull.blocks := by
      show _ ++ _ ++ [] = _
      rw [List.drop_zero, List.append_nil]
      rfl
    rw [this]
    exact hr2
  refine (loop_start hp h true hA2 cM_is hr2' hg2).bind fun st3 ⟨g3, hT3⟩ => ?_
  exact loop_run hp h hd (by omega) hf (by omega) true _ 0 rfl (hpos true) hT3

end

#guard_axioms dropFlushes_spec

end

end ProverAsm.Bus.X64.LayoutTables.DropFlushes
