module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Mem
public import ProverAsm.Runtime.Hole

/-!
# The function's runtime across a call into the runtime

`RtIn.call`: after a call whose `RtPost` takes the runtime from `σ` (`RtIn`'s) to `σ'`, the
caller's gift `G` within the function's blocks `nb`, the callee's scratch stack within the
function's stack, the function holds `nb'`: the blocks of `nb` still live, and blocks the call
handed out. `RtIn.alloc` is the case of an allocation (`malloc`): `nb ++ [(p, n)]`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr

set_option Elab.async false

@[expose] public section

/-- `RtIn` at the runtime state `σ` (the same conjuncts, `TABLES`' provenance `TabFrom` and the hole
`HoleKept` last). -/
def RtInAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (nb : List HeapBlock)
    (σ : RtState) (d : MachineData) : Prop :=
  d.df = false ∧ ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d ∧ GPowTablesAt σ d.dmem ∧
    KeepsLive σ0 σ ∧ NewLiveIn σ0 σ d.dmem nb ∧ Owned σ0 m0 σ nb ∧ NewFrom σ0 m0 σ ∧
    (∀ b ∈ nb, b ∉ gPowBlocks d.dmem) ∧ TabFrom σ0 m0 d.dmem ∧ HoleKept m0 d

theorem rtIn_iff [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 d : MachineData}
    {nb : List HeapBlock} : RtIn rt σ0 m0 nb d ↔ ∃ σ, RtInAt rt σ0 m0 nb σ d := by
  constructor
  · rintro ⟨h1, σ, h⟩; exact ⟨σ, h1, h⟩
  · rintro ⟨σ, h1, h⟩; exact ⟨h1, σ, h⟩

/-- `TABLES` in memory, its buffers live at `σ'` instead. -/
theorem gPowTablesMem_live [Kraken.Labels] {L L' : BitVec 64 × Nat → Prop} {d : DataMem}
    (h : GPowTablesMem L d) (hL : ∀ t ∈ gPowBlocks d, L' t) : GPowTablesMem L' d := by
  obtain ⟨hmap, hnw, hal, hst⟩ := h
  refine ⟨hmap, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hk2⟩
  · exact .inl h3
  · refine .inr ⟨h0, fun j hj => ?_⟩
    obtain ⟨buf, cap, hc, hp, hl, hcap, -, hks⟩ := hk2 j hj
    refine ⟨buf, cap, hc, hp, hl, hcap, hL _ ?_, hks⟩
    have hw0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 := h0.2
    have hwp := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have hwc := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    simp only [gPowBlocks, TablesBuilt, hw0, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨j, hj, by simp only [off] at hwp hwc; rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

/-- A live block's byte is no other live block's. -/
theorem live_apart_ne {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b c : HeapBlock}
    (hb : b ∈ σ.live) (hc : c ∈ σ.live) (hne : b ≠ c) : Apart b.1 b.2 c.1 c.2 :=
  pairwise_apart h.2.1 hb hc hne

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- A byte of the function's blocks is the runtime's at the entry or was not data memory then. -/
theorem nb_bytes {nb : List HeapBlock} {σ : RtState} {d : MachineData}
    (h : RtInAt rt σ0 m0 nb σ d) {a : BitVec 64} (ha : InRegions nb a) : σ0.own a ∨ Unm m0 a := by
  obtain ⟨-, hrt, -, -, -, ⟨-, how⟩, -, -, -⟩ := h
  obtain ⟨b, hb, hin⟩ := ha
  obtain ⟨i, hi, rfl⟩ := Coll.off_of_inRange (hrt.2.1.1.2.2 b (how b hb).2.1).2.1 hin
  exact (how b hb).2.2 i hi

/-- **The function's runtime across a call into the runtime**, `σ` to `σ'`, which takes `G` among
`nb`'s bytes, uses a scratch stack within the function's, keeps the live blocks not the
function's, and leaves the function `nb'`: the blocks of `nb` still live, and new live blocks
handed out of the runtime's memory, unmapped memory or `G`. -/
theorem RtInAt.call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb nb' : List HeapBlock}
    {σ σ' : RtState} {d1 d2 : MachineData} (h : RtInAt rt σ0 m0 nb σ d1) {Sc : Nat}
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sc σ σ' G d1 d2) (hk0 : Kept m0.dmem d1.dmem)
    (hdf : d2.df = false) (hG : ∀ a, G a → InRegions nb a)
    (hsc : ∀ a, scratch d1 Sc a → scratchRet m0 S a)
    (hkeep : ∀ b ∈ σ.live, b ∉ nb → b ∈ σ'.live) (hl : ∀ b ∈ σ'.live, b ∈ σ.live ∨ b ∈ nb')
    (hkeep2 : ∀ b ∈ nb, b ∈ σ'.live → b ∈ nb') (hnd : nb'.Nodup) (hlive : ∀ b ∈ nb', b ∈ σ'.live)
    (hnew : ∀ b ∈ nb', b ∉ nb → ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ G (b.1 + BitVec.ofNat 64 i))
    (hh : HoleKept d1 d2) :
    RtInAt rt σ0 m0 nb' σ' d2 := by
  have h0 := h
  obtain ⟨hdf1, hrt, htab, hkl, hnl, ⟨hnd0, how⟩, hnf, hnt, htf, hhk⟩ := h0
  obtain ⟨hsv, hinv', hla', hso, hown', hgot'⟩ := hpost
  have hsafe : ∀ a, ¬σ0.own a → ¬Unm m0 a → ¬InRegions nb a := fun a h1 h2 hin =>
    (nb_bytes h hin).elim h1 h2
  -- the bytes a call may change
  let R : BitVec 64 → Prop := fun p ↦ σ.own p ∨ scratch d1 Sc p ∨ G p ∨ (d1.dmem.get? p).isNone
  have hR : ∀ p, R p → σ.own p ∨ scratchRet m0 S p ∨ InRegions nb p ∨ Unm m0 p := by
    intro p hp
    rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl (hsc p hp))
    · exact .inr (.inr (.inl (hG p hp)))
    · refine .inr (.inr (.inr ?_))
      unfold Unm
      cases h0 : m0.dmem.get? p with
      | none => rfl
      | some _ =>
        have := hk0 p (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp hp] at this
        cases this
  -- a byte of the runtime's after the call was the runtime's at the entry or unmapped then
  have hown0 : ∀ p, σ'.own p → σ0.own p ∨ Unm m0 p := by
    intro p hp
    rcases hown' p hp with hp | hp | hp
    · exact hrt.2.2 p hp
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? p with
      | none => rfl
      | some _ =>
        have := hk0 p (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp hp] at this
        cases this
    · exact nb_bytes h (hG p hp)
  -- `TABLES`' bytes and buffers are none of those
  have htabB : ∀ i < 56, ¬R (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := by
    intro i hi hp
    have hs := (tables_safe hpre hi).1
    rcases hR _ hp with hp | hp | hp | hp
    · exact htab.1 i hi hp
    · exact hs.2.2 hp
    · exact hsafe _ hs.2.1 hs.not_unm hp
    · exact hs.not_unm hp
  have hbufB : ∀ t ∈ gPowBlocks d1.dmem, ∀ i < t.2, ¬R (t.1 + BitVec.ofNat 64 i) := by
    intro t ht i hi hp
    have htl := gPowBlocks_live htab ht
    obtain ⟨hmapt, hnwt, -⟩ := hrt.2.1.1.2.2 t htl
    rcases hp with hp | hp | hp | hp
    · exact hrt.2.1.1.1 t htl i hi hp
    · exact live_off_stack hpre hnf htl hi (hsc _ hp)
    · obtain ⟨b, hb, hin⟩ := hG _ hp
      exact not_inRange_of_apart hnwt (hrt.2.1.1.2.2 b (how b hb).2.1).2.1
        (ProverAsm.Bus.X64.BTree.apart_symm (nb_tables_apart (rtIn_iff.mpr ⟨σ, h⟩) b hb t ht)) hi hin
    · have := hmapt i hi
      rw [Option.isNone_iff_eq_none.mp hp] at this
      cases this
  have hsame : ∀ i < 56, d2.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d1.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi => hso _ (htabB i hi)
  have hgp : gPowBlocks d2.dmem = gPowBlocks d1.dmem := gPowBlocks_frame hsame
  have hk12 : Kept d1.dmem d2.dmem := hsv.2
  -- a block of `σ0` is none of the function's
  have hnb0 : ∀ b ∈ σ0.live, b ∉ nb := by
    intro b hb0 hb
    obtain ⟨hpos, -, hbytes⟩ := how b hb
    obtain ⟨hm0, -, -⟩ := (pre_rt hpre).2.2.1.2.2 b hb0
    rcases hbytes 0 hpos with ho | hu
    · exact (pre_rt hpre).2.2.1.1 b hb0 0 hpos ho
    · have := hm0 0 hpos
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  -- a new block's bytes
  have hnewB : ∀ b ∈ nb', ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := by
    intro b hb i hi
    by_cases hbo : b ∈ nb
    · exact (how b hbo).2.2 i hi
    · rcases hnew b hb hbo i hi with hp | hp | hp
      · exact hrt.2.2 _ hp
      · refine .inr ?_
        cases h0 : m0.dmem.get? (b.1 + BitVec.ofNat 64 i) with
        | none => rfl
        | some _ =>
          have := hk0 _ (by rw [h0]; rfl)
          rw [Option.isNone_iff_eq_none.mp hp] at this
          cases this
      · exact nb_bytes h (hG _ hp)
  refine ⟨hdf, ⟨hinv', ⟨hla', hgot'.1, hgot'.2.1.trans hrt.threads.1, hgot'.2.2.trans hrt.threads.2⟩, hown0⟩, ⟨fun i hi ho => ?_, ?_⟩, fun b hb => ?_, ?_, ⟨hnd,
    fun b hb => ⟨(hla'.2.2 b (hlive b hb)).2.2.2.2.1, hlive b hb, hnewB b hb⟩⟩, ?_, ?_, ?_,
    hhk.trans hh⟩
  · have hs := (tables_safe hpre hi).1
    rcases hown' _ ho with hp | hp | hp
    · exact htab.1 i hi hp
    · have := hk0 _ hs.1
      rw [Option.isNone_iff_eq_none.mp hp] at this
      cases this
    · exact hsafe _ hs.2.1 hs.not_unm (hG _ hp)
  · refine gPowTablesMem_live (L := (· ∈ σ.live))
      (gPowTablesMem_frame htab.2 hk12 hsame fun t ht i hi => hso _ (hbufB t ht i hi)) ?_
    intro t ht
    rw [hgp] at ht
    exact hkeep t (gPowBlocks_live htab ht) fun hn => hnt t hn ht
  · exact hkeep b (hkl b hb) (hnb0 b hb)
  · intro b hb hb0
    rcases hl b hb with hbs | hbn
    · rcases hnl b hbs hb0 with hn | ht
      · exact .inl (hkeep2 b hn hb)
      · exact .inr (by rw [hgp]; exact ht)
    · exact .inl hbn
  · intro b hb hb0 i hi
    rcases hl b hb with hbs | hbn
    · exact hnf b hbs hb0 i hi
    · exact hnewB b hbn i hi
  · intro b hb ht
    rw [hgp] at ht
    by_cases hbo : b ∈ nb
    · exact hnt b hbo ht
    · have htl := gPowBlocks_live htab ht
      obtain ⟨hmapt, -, -, -, hpos, -⟩ := hrt.2.1.1.2.2 b htl
      rcases hnew b hb hbo 0 hpos with hp | hp | hp
      · exact hrt.2.1.1.1 b htl 0 hpos hp
      · have := hmapt 0 hpos
        rw [Option.isNone_iff_eq_none.mp hp] at this
        cases this
      · exact hbufB b ht 0 hpos (.inr (.inr (.inl hp)))
  · rw [TabFrom, hgp]
    exact htf

/-- **The function's runtime across an allocation** of `n` bytes at `p` (not `0`). -/
theorem RtInAt.alloc (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb : List HeapBlock}
    {σ σ' : RtState} {d1 d2 : MachineData} (h : RtInAt rt σ0 m0 nb σ d1) {Sc n : Nat}
    {p : BitVec 64} {al : BitVec 64 → Prop} (hal : Allocated rt Sc σ σ' d1 d2 p n al) (hp : p ≠ 0)
    (hk0 : Kept m0.dmem d1.dmem) (hdf : d2.df = false)
    (hsc : ∀ a, scratch d1 Sc a → scratchRet m0 S a) :
    RtInAt rt σ0 m0 (nb ++ [(p, n)]) σ' d2 ∧ Handed Sc σ σ' (fun _ ↦ False) d1 d2 p n := by
  obtain ⟨hpost, ⟨h0, -⟩ | ⟨-, hH, -, hlv⟩, hh⟩ := hal
  · exact absurd h0 hp
  have hnb : ∀ b ∈ nb, b ∈ σ.live := fun b hb => (h.2.2.2.2.2.1.2 b hb).2.1
  have hpn : (p, n) ∈ σ'.live := by rw [hlv]; exact List.mem_cons_self
  have hpos : 0 < n := (hpost.2.2.1.2.2 _ hpn).2.2.2.2.1
  have hnotin : (p, n) ∉ nb := by
    intro hin
    have hl := hnb _ hin
    obtain ⟨hmap, -⟩ := h.2.1.2.1.1.2.2 _ hl
    rcases (hH.2.2 0 hpos).1 with ho | hu | hf
    · exact h.2.1.2.1.1.1 _ hl 0 hpos ho
    · have := hmap 0 hpos
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · exact hf
  refine ⟨RtInAt.call hpre h hpost hk0 hdf (fun _ h => h.elim) hsc
    (fun b hb _ => by rw [hlv]; exact List.mem_cons_of_mem _ hb) (fun b hb => ?_)
    (fun b hb _ => List.mem_append_left _ hb)
    (List.nodup_append.mpr ⟨h.2.2.2.2.2.1.1, List.nodup_singleton _, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun he => hnotin (he ▸ ha)⟩)
    (fun b hb => ?_) (fun b hb hbo i hi => ?_) hh, hH⟩
  · rw [hlv] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr (List.mem_append_right _ List.mem_cons_self)
    · exact .inl hb
  · rcases List.mem_append.mp hb with hb | hb
    · rw [hlv]; exact List.mem_cons_of_mem _ (hnb b hb)
    · rw [List.mem_singleton] at hb; subst hb; exact hpn
  · rcases List.mem_append.mp hb with hb | hb
    · exact absurd hb hbo
    · rw [List.mem_singleton] at hb
      subst hb
      exact (hH.2.2 i hi).1

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
