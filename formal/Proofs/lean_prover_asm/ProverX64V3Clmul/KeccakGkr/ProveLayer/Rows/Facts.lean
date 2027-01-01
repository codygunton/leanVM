module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Words
public import ProverAsm.Model.KeccakGkr.Layer.Local
public import ProverAsm.Contract.Prove.ImageListsAll
import ProverAsm.Heavy

/-!
# What the run of `prove_layer` keeps, for the regions of its walks (x86-64)

- `Rx.Run.blk`: bytes of a block of the run are a region, off the frame;
- `Rx.Run.img`: the linked file's read-only objects are as at the entry, and a region; `redTab`: the reduction's table, its two words;
- `EntryAt`, `TabAt`: the position tables in memory.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region)
open ProverAsm.Contract.Prove.EntryImage (FileAt LinkOk proveImageAll)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (scratchBlocks inRange_of_lt eq_add_of_inRange)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry)
open LeanVM.Parameters

@[expose] public section

/-- An entry `(w, t₀, t₁, t₂)` of the position tables at `p`. -/
def EntryAt (d : DataMem) (p : BitVec 64) (t : LocalEntry) : Prop :=
  ElemAt d p t.w ∧ ElemAt d (p + 24#64) t.t0 ∧ ElemAt d (p + 48#64) t.t1 ∧ ElemAt d (p + 72#64) t.t2

/-- The position tables at `p`, `96` bytes an entry. -/
def TabAt (d : DataMem) (p : BitVec 64) (t : Array LocalEntry) : Prop := ∀ i < t.size, EntryAt d (p + BitVec.ofNat 64 (96 * i)) (t.getD i zeroEntry)

end

public section

theorem EntryAt.congr {d d' : DataMem} {p : BitVec 64} {t : LocalEntry} (h : EntryAt d p t) (he : ∀ i < 96, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : EntryAt d' p t := by
  have e : ∀ o, o + 24 ≤ 96 → ∀ i < 24, d'.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he _ (by omega)
  exact ⟨ElemAt.congr h.1 fun i hi ↦ he i (by omega), ElemAt.congr h.2.1 (e 24 (by decide)), ElemAt.congr h.2.2.1 (e 48 (by decide)), ElemAt.congr h.2.2.2 (e 72 (by decide))⟩

/-- The same bytes at another place. -/
theorem EntryAt.congrTo {d d' : DataMem} {p p' : BitVec 64} {t : LocalEntry} (h : EntryAt d p t) (he : ∀ i < 96, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : EntryAt d' p' t := by
  have e : ∀ {o} {y : E}, o + 24 ≤ 96 → ElemAt d (p + BitVec.ofNat 64 o) y → ElemAt d' (p' + BitVec.ofNat 64 o) y := fun {o y} ho hy ↦ elemAt_iff.mpr fun k hk i hi ↦ by
    have := elemAt_iff.mp hy k hk i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
    rw [he _ (by omega)]
    exact this
  have h0 := e (o := 0) (by decide) ((BitVec.add_zero p).symm ▸ h.1)
  exact ⟨(BitVec.add_zero p') ▸ h0, e (o := 24) (by decide) h.2.1, e (o := 48) (by decide) h.2.2.1, e (o := 72) (by decide) h.2.2.2⟩

theorem TabAt.congr {d d' : DataMem} {p : BitVec 64} {t : Array LocalEntry} (h : TabAt d p t)
    (he : ∀ i < 96 * t.size, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) : TabAt d' p t := fun i hi ↦ EntryAt.congr (h i hi) fun j hj ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he _ (by omega)

/-- Element `j` of an entry. -/
theorem EntryAt.el {d : DataMem} {p : BitVec 64} {t : LocalEntry} (h : EntryAt d p t) :
    ElemAt d (p + BitVec.ofNat 64 (24 * 0)) t.w ∧ ElemAt d (p + BitVec.ofNat 64 (24 * 1)) t.t0 ∧ ElemAt d (p + BitVec.ofNat 64 (24 * 2)) t.t1 ∧ ElemAt d (p + BitVec.ofNat 64 (24 * 3)) t.t2 :=
  ⟨by rw [show p + BitVec.ofNat 64 (24 * 0) = p from BitVec.add_zero p]; exact h.1, h.2.1, h.2.2.1, h.2.2.2⟩

section
variable [Kraken.Labels] {c : LCall} {x : Rx} {d : MachineData}

/-- A byte of the frame is on the call's stack. -/
theorem frame_ret (he : LEntry c) {q : BitVec 64} (hq : InRange c.l 74480 q) : scratchRet c.m0 c.N q := he.stk_ret (he.frameOk.1.frame_stk hq)

/-- **A block of the run**: data memory off the frame, none the runtime's. -/
theorem Rx.Run.blk (he : LEntry c) (h : x.Run c d) {b : Region} (hb : b ∈ x.bl) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ b.2) :
    Reg1 c.dc d (b.1 + BitVec.ofNat 64 o, n) ∧ ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → InRange b.1 b.2 q := by
  obtain ⟨hm, hnw, -⟩ := h.frame.2.2.1.2.2 b (h.blocks b hb).1
  have hnw' : b.1.toNat + b.2 ≤ 2 ^ 64 := hnw
  have hin : ∀ q, InRange (b.1 + BitVec.ofNat 64 o) n q → InRange b.1 b.2 q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_of_lt _ (by omega)
  have e : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨hn, fun i hi ↦ ?_, ?_, fun q hq hf ↦ (h.block_off he hb (hin q hq)).1 (frame_ret he hf)⟩, hin⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
  · show (b.1 + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    omega

/-- Two blocks of the run, one of them not the other, share no byte. -/
theorem Rx.Run.apart (h : x.Run c d) {b b' : Region} (hb : b ∈ x.bl) (hb' : b' ∈ x.bl) (hne : b ≠ b') {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬InRange b'.1 b'.2 q := fun hq' ↦ by
  have ha : Apart b.1 b.2 b'.1 b'.2 := @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ h.blApart _ hb _ hb' hne
  have n1 : b.1.toNat + b.2 ≤ 2 ^ 64 := (h.frame.2.2.1.2.2 b (h.blocks b hb).1).2.1
  have n2 : b'.1.toNat + b'.2 ≤ 2 ^ 64 := (h.frame.2.2.1.2.2 b' (h.blocks b' hb').1).2.1
  rw [ProverX64V3Clmul.Runtime.inRange_iff n1] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff n2] at hq'
  unfold Apart at ha
  omega

/-- **The file's read-only objects** are as at the entry, data memory off the stack, none the runtime's. -/
theorem Rx.Run.img (he : LEntry c) (h : x.Run c d) {q : BitVec 64} (hq : InRegions (proveImageAll.fixed) q) :
    d.dmem.get? q = c.m0.dmem.get? q ∧ (d.dmem.get? q).isSome ∧ ¬x.σ.own q ∧ ¬scratchRet c.m0 c.N q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.image.2 q hq
  have hl : ¬(oldLine c q ∨ ProofB c q) := fun hg ↦ hg.elim (fun hg ↦ h7 (.inr (.inr hg))) fun hg ↦ h6 (block_blocks hg)
  have hw : ¬Wr c q := by
    rintro (hw | hw | hw | hw | hw)
    · exact h3 (scratch_ret hw)
    · exact h4 ⟨_, List.mem_cons_self .., hw⟩
    · obtain ⟨b, hb, hw⟩ := hw
      exact h4 ⟨b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))), hw⟩
    · exact h5 hw
    · exact h7 hw
  have hg := h.frame.get_eq h2 hw hl h1
  refine ⟨hg, by rw [hg]; exact h1, fun ho ↦ ?_, h3⟩
  rcases h.frame.2.2.2.2.1 q ho with h' | h' | h'
  · exact h2 h'
  · exact ProverX64V3Clmul.KeccakGkr.Prove.not_unm_of_isSome h1 h'
  · exact hl h'

/-- No block of the run has a byte of the file's read-only objects. -/
theorem Rx.Run.img_blk (he : LEntry c) (h : x.Run c d) {q : BitVec 64} (hq : InRegions (proveImageAll.fixed) q) {b : Region} (hb : b ∈ x.bl) : ¬InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.image.2 q hq
  rcases (h.blocks b hb).2.2 q hin with h' | h' | h' | h'
  · exact h2 h'
  · exact ProverX64V3Clmul.KeccakGkr.Prove.not_unm_of_isSome h1 h'
  · exact h7 (.inr (.inr h'))
  · exact h6 (block_blocks h')

/-- An object of the file as a region. -/
theorem Rx.Run.imgReg (he : LEntry c) (hl : LinkOk proveImageAll) (h : x.Run c d) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (h0 : 0 < r.2) : Reg1 c.dc d r :=
  ⟨h0, fun _ hi ↦ (h.img he ⟨r, hr, inRange_of_lt _ hi⟩).2.1, hl.noWrap r (List.mem_append_left _ hr), fun _ hq hf ↦ (h.img he ⟨r, hr, hq⟩).2.2.2 (frame_ret he hf)⟩

end

/-! ## The regions of a template -/

section
variable [Kraken.Labels] {c : LCall} {d : MachineData}

/-- Read-only regions. -/
theorem RegsAt.ro {B : Cut2} {g : Nat → BitVec 64} {rs : List (Nat × Nat)} (hrs : B.rs = (17, 74480) :: rs) (hro : (List.range rs.length).all (fun r ↦ decide (r + 1 ∈ B.ro)) = true)
    (h : ∀ e ∈ rs, Reg1 c.dc d (g e.1, e.2)) : RegsAt c d B g := by
  have key : ∀ r b n, 1 ≤ r → (B.regions g)[r]? = some (b, n) → ∃ e ∈ rs, g e.1 = b ∧ e.2 = n ∧ r ∈ B.ro := fun r b n hr hb ↦ by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Cut.regions_get, hrs, List.getElem?_cons_succ] at hb
    obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨h1, h2⟩ := Prod.mk.inj he'
    exact ⟨e, List.mem_of_getElem? he, h1, h2, of_decide_eq_true (List.all_eq_true.mp hro r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp he).1))⟩
  refine ⟨fun r b n hr hb ↦ ?_, fun r r' b b' n n' hr _ _ hn hb _ ↦ ?_⟩
  · obtain ⟨e, he, rfl, rfl, -⟩ := key r b n hr hb
    exact h e he
  · obtain ⟨-, -, -, -, h'⟩ := key r b n hr hb
    exact absurd h' hn

/-- Regions, those of `wr` written: no byte of these is in another region. -/
theorem RegsAt.of {B : Cut2} {g : Nat → BitVec 64} {rs : List (Nat × Nat)} (hrs : B.rs = (17, 74480) :: rs) {wr : List (Nat × Nat)} (hnd : rs.Nodup)
    (hro : (List.range rs.length).all (fun r ↦ decide (r + 1 ∈ B.ro) || decide (rs.getD r (0, 0) ∈ wr)) = true)
    (h : ∀ e ∈ rs, Reg1 c.dc d (g e.1, e.2)) (ha : ∀ e ∈ wr, ∀ e' ∈ rs, e ≠ e' → ∀ q, InRange (g e.1) e.2 q → ¬InRange (g e'.1) e'.2 q) : RegsAt c d B g := by
  have key : ∀ r b n, 1 ≤ r → (B.regions g)[r]? = some (b, n) → ∃ e, rs[r - 1]? = some e ∧ g e.1 = b ∧ e.2 = n := fun r b n hr hb ↦ by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Cut.regions_get, hrs, List.getElem?_cons_succ] at hb
    obtain ⟨e, he, he'⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨h1, h2⟩ := Prod.mk.inj he'
    exact ⟨e, he, h1, h2⟩
  refine ⟨fun r b n hr hb ↦ ?_, fun r r' b b' n n' hr hr' hne hn hb hb' ↦ ?_⟩
  · obtain ⟨e, he, rfl, rfl⟩ := key r b n hr hb
    exact h e (List.mem_of_getElem? he)
  · obtain ⟨e, he, rfl, rfl⟩ := key r b n hr hb
    obtain ⟨e', he', rfl, rfl⟩ := key r' b' n' hr' hb'
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    have hw := List.all_eq_true.mp hro (r - 1) (List.mem_range.mpr hlt)
    rw [show r - 1 + 1 = r by omega, List.getD_eq_getElem?_getD, he] at hw
    simp only [Bool.or_eq_true, decide_eq_true_eq, Option.getD_some] at hw
    have hee : e ≠ e' := fun heq ↦ by
      have h1 := List.getElem?_eq_some_iff.mp he
      have h2 := List.getElem?_eq_some_iff.mp he'
      have := (List.Nodup.getElem_inj_iff hnd).mp (h1.2.trans (heq.trans h2.2.symm))
      omega
    obtain ⟨p1, -, n1, -⟩ := h e (List.mem_of_getElem? he)
    obtain ⟨p2, -, n2, -⟩ := h e' (List.mem_of_getElem? he')
    exact apart_of_off n2 n1 p2 p1 fun q h1 h2 ↦ ha e (hw.resolve_left hn) e' (List.mem_of_getElem? he') hee q h2 h1

end

/-! ## The reduction's table -/

/-- The table's bytes. -/
@[expose] def redB : List UInt8 := [0, 27, 45, 54, 90, 65, 119, 108, 175, 180, 130, 153, 245, 238, 216, 195]

theorem red_mem : (".LCPI228_3", redB) ∈ proveImageAll.tables ∧ (".LCPI228_3", 16) ∈ proveImageAll.aligns := by decide +kernel

theorem red_words : (∀ i < 8, redB[i]? = some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) i)) ∧
    ∀ i < 8, redB[8 + i]? = some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1) i) := by decide +kernel

theorem red_fixed [Kraken.Labels] : (addrOf ".LCPI228_3", 16) ∈ proveImageAll.fixed :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, red_mem.1, rfl⟩)))

/-- **The reduction's table**: a region, aligned, its two words. -/
theorem Rx.Run.redTab [Kraken.Labels] {c : LCall} {x : Rx} {d : MachineData} (he : LEntry c) (hl : LinkOk proveImageAll) (h : x.Run c d) :
    Reg1 c.dc d (addrOf ".LCPI228_3", 16) ∧ (addrOf ".LCPI228_3").toNat % 16 = 0 ∧
      (∀ i < 8, d.dmem.get? (addrOf ".LCPI228_3" + BitVec.ofNat 64 i) = some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) i)) ∧
      ∀ i < 8, d.dmem.get? (addrOf ".LCPI228_3" + BitVec.ofNat 64 (8 + i)) = some (Sym.byteOf (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1) i) := by
  have hr : (addrOf ".LCPI228_3", 16) ∈ proveImageAll.fixed := red_fixed
  have hb : ∀ i (hi : i < 16), d.dmem.get? (addrOf ".LCPI228_3" + BitVec.ofNat 64 i) = redB[i]? := fun i hi ↦ by
    have hi' : i < redB.length := hi
    exact (h.img he (q := addrOf ".LCPI228_3" + BitVec.ofNat 64 i) ⟨_, hr, inRange_of_lt _ hi⟩).1.trans (((he.image.1.table _ red_mem.1).1 i hi').trans (List.getElem?_eq_getElem hi').symm)
  exact ⟨h.imgReg he hl hr (Nat.succ_pos 15), hl.align _ red_mem.2, fun i hi ↦ (hb i (by omega)).trans (red_words.1 i hi), fun i hi ↦ (hb (8 + i) (by omega)).trans (red_words.2 i hi)⟩

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows
