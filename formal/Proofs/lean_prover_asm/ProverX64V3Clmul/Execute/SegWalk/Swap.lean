module

public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree

/-!
# A segment's machine after a call swaps one of its blocks (x86-64)

A call that grows or rehashes one of the segment's tables or `Vec`s (`reserve_rehash`, `insert`,
`grow_one`) frees the blocks `o` and hands out the blocks `nw` (or keeps them: `nw = o`), out of
the runtime's memory, unmapped memory or `o`. The segment's blocks are then `A ++ nw ++ C` for
`A ++ o ++ C`. `SegHeld.swap`: the machine's layout facts (its regions apart, none the runtime's,
the constants and `TABLE` apart, the blocks live) carry over from `SegHeld` to the new runtime
state and tables, given the new contents.

The argument for a new block `b` and an old region `x`: a byte of both would be one of `b`'s,
hence the runtime's, unmapped or `o`'s (`fresh`), and one of `x`'s, hence neither the runtime's
nor unmapped, and apart from `o` (`Solid`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' apart_of_pairwise)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-! ## Regions -/

section regions

variable {σ : RtState} {d : DataMem} {o : List Region}

/-- **A region a new block is apart from**: not wrapping, not empty, its bytes data memory and not
the runtime's, apart from the freed blocks `o`. -/
structure Solid (σ : RtState) (d : DataMem) (o : List Region) (x : Region) : Prop where
  nw : NoWrap x.1 x.2
  pos : 0 < x.2
  byte : ∀ p, InRange x.1 x.2 p → ¬ σ.own p ∧ (d.get? p).isSome
  apart : ∀ q ∈ o, Apart x.1 x.2 q.1 q.2

/-- A block handed out of the runtime's memory, unmapped memory or `o`. -/
def FreshIn (σ : RtState) (d : DataMem) (o : List Region) (b : Region) : Prop :=
  ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d.get? p).isNone ∨ InRegions o p

theorem apart_of_bytes {x b : Region} (hx : NoWrap x.1 x.2) (hb : NoWrap b.1 b.2) (hxp : 0 < x.2)
    (hbp : 0 < b.2) (h : ∀ p, InRange x.1 x.2 p → InRange b.1 b.2 p → False) :
    Apart x.1 x.2 b.1 b.2 := by
  by_contra hna
  unfold Apart at hna
  rcases Nat.le_total x.1.toNat b.1.toNat with hle | hle
  · exact h b.1 ((inRange_toNat hx).2 ⟨hle, by omega⟩) ((inRange_toNat hb).2 ⟨le_rfl, by omega⟩)
  · exact h x.1 ((inRange_toNat hx).2 ⟨le_rfl, by omega⟩) ((inRange_toNat hb).2 ⟨hle, by omega⟩)

/-- **A fresh block is apart from a solid region.** -/
theorem Solid.apart_fresh {x b : Region} (hx : Solid σ d o x) (ho : ∀ q ∈ o, NoWrap q.1 q.2)
    (hb : NoWrap b.1 b.2) (hbp : 0 < b.2) (hf : FreshIn σ d o b) : Apart x.1 x.2 b.1 b.2 :=
  apart_of_bytes hx.nw hb hx.pos hbp fun p hpx hpb ↦ by
    obtain ⟨hno, hm⟩ := hx.byte p hpx
    rcases hf p hpb with h' | h' | ⟨q, hq, hpq⟩
    · exact hno h'
    · simp_all
    · exact not_inRange_of_apart' hx.nw (ho q hq) (hx.apart q hq) hpx hpq

/-- **Replacing the middle of a disjoint list** by disjoint regions apart from the rest. -/
theorem disjoint_replace {P o nw Q : List Region} (h : Disjoint (P ++ o ++ Q))
    (hnw : Disjoint nw) (hx : ∀ x ∈ P ++ Q, ∀ b ∈ nw, Apart x.1 x.2 b.1 b.2) :
    Disjoint (P ++ nw ++ Q) := by
  obtain ⟨hw, hp⟩ := h
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact hw r (by simp [hr])
    · exact hnw.1 r hr
    · exact hw r (by simp [hr])
  · simp only [List.pairwise_append, List.mem_append] at hp ⊢
    obtain ⟨⟨hP, -, hPo⟩, hQ, hPoQ⟩ := hp
    refine ⟨⟨hP, hnw.2, fun a ha b hb ↦ hx a (by simp [ha]) b hb⟩, hQ, ?_⟩
    rintro a (ha | ha) b hb
    · exact hPoQ a (.inl ha) b hb
    · exact Hints.apart_symm (hx b (by simp [hb]) a ha)

theorem apart_self_pos {x : Region} (h : Apart x.1 x.2 x.1 x.2) : x.2 = 0 := by
  unfold Apart at h; omega

/-- A byte of a region apart from `o`, neither wrapping, is in none of `o`'s. -/
theorem not_inRegions_of_apart {x : Region} {p : BitVec 64} (hx : NoWrap x.1 x.2)
    (ho : ∀ q ∈ o, NoWrap q.1 q.2) (hap : ∀ q ∈ o, Apart x.1 x.2 q.1 q.2)
    (hp : InRange x.1 x.2 p) : ¬ InRegions o p := fun ⟨q, hq, hpq⟩ ↦
  not_inRange_of_apart' hx (ho q hq) (hap q hq) hp hpq

/-- Bytes of a mapped block. -/
theorem mapped_byte {a p : BitVec 64} {k : Nat} (h : Mapped d a k) (hp : InRange a k p) :
    (d.get? p).isSome := by
  have := h _ hp
  rwa [show a + BitVec.ofNat 64 (p - a).toNat = p by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at this

/-- `FROBENIUS`' 6144 bytes are data memory. -/
theorem frob_mapped {a : BitVec 64} (h : Field.Inv.FrobeniusAt d a) : Mapped d a 6144 := by
  intro q hq
  have hj : q / 2048 < 3 := by omega
  have hi : q % 2048 / 8 < 256 := by omega
  have := h (q / 2048) hj (q % 2048 / 8) hi (q % 8) (by simp; omega)
  have he : a + BitVec.ofNat 64 (2048 * (q / 2048)) + BitVec.ofNat 64 (8 * (q % 2048 / 8)) +
      BitVec.ofNat 64 (q % 8) = a + BitVec.ofNat 64 q := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2; omega
  rw [he] at this
  rw [this]; rfl

end regions

/-! ## The swap -/

section swap

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb : Option GPowHdr} {m : MachineData} {d' : DataMem}

/-- **The machine after a call that swaps the blocks `o` for `nw`**: the segment's blocks
`A ++ nw ++ C` for `A ++ o ++ C`; `nw` disjoint, not empty, `o` itself or handed out
(`FreshIn`); the runtime's live blocks `o` swapped for `nw`, its memory what it owned, what was
unmapped and `o`; the empty tables' static groups among the old ones; the new contents (`full`,
`cells`) and the rest of the footprint (`hag`) given. -/
theorem SegHeld.swap (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) (hcaps : h'.x.CapsOk)
    {A C o nw : List Region}
    (hb : h.blocks = A ++ o ++ C) (hb' : h'.blocks = A ++ nw ++ C)
    (hnwD : Disjoint nw) (hnwP : ∀ b ∈ nw, 0 < b.2)
    (hfr : nw = o ∨ ∀ b ∈ nw, FreshIn σ m.dmem o b)
    (hlive : ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ o) ∨ b ∈ nw)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions o p)
    (hla : LiveApart σ' d') (hgs : GotSlots σ' d')
    (hk : KeptOff (fun p ↦ σ.own p ∨ InRegions o p) m.dmem d')
    (hemp : ∀ c ∈ emptyCtrls h', c ∈ emptyCtrls h) (hmem : s'.mem = s.mem)
    (full : SegFullAt d' sa h' s'.seg pgt ga n)
    (hcells : ∀ k < pageCells * n, segReads s'.seg k = true →
      CellAt d' (cellAddr pg k) (s.mem.cells k))
    (hag : ∀ p, (InRange pgt (8 * n) p ∨ InRange ga gpowBytes p ∨
      InRegions (gh.blocks s.mem.g) p ∨ TableMem tb p ∨ ∃ c ∈ emptyCtrls h', InRange c 16 p) →
      d'.get? p = m.dmem.get? p) :
    SegHeld σ' d' sa h' s' pg pgt ga n gh tb := by
  have H := O.held
  set d := m.dmem with hd
  set F : List Region := (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n
  set G := gh.blocks s.mem.g
  have hg : s'.mem.g = s.mem.g := by rw [hmem]
  have hR : segRegions sa ga pgt n pg h gh s.mem.g = (F ++ A) ++ o ++ (C ++ G) := by
    simp [segRegions, F, G, hb, List.append_assoc]
  have hR' : segRegions sa ga pgt n pg h' gh s'.mem.g = (F ++ A) ++ nw ++ (C ++ G) := by
    simp [segRegions, F, G, hb', hg, List.append_assoc]
  have hdisj := H.disj
  rw [hR] at hdisj
  have hpw := hdisj.2
  simp only [List.pairwise_append, List.mem_append] at hpw
  obtain ⟨⟨-, -, hPo⟩, -, hPoQ⟩ := hpw
  -- Membership.
  have memR : ∀ x, x ∈ (F ++ A) ++ (C ++ G) ∨ x ∈ o →
      x ∈ segRegions sa ga pgt n pg h gh s.mem.g := fun x hx ↦ by
    rw [hR]; simp only [List.mem_append] at hx ⊢; tauto
  have oR : ∀ q ∈ o, q ∈ segRegions sa ga pgt n pg h gh s.mem.g := fun q hq ↦ memR q (.inr hq)
  have oNW : ∀ q ∈ o, NoWrap q.1 q.2 := fun q hq ↦ H.disj.1 q (oR q hq)
  have oPos : ∀ q ∈ o, 0 < q.2 := fun q hq ↦ H.pos q (by rw [hb]; simp [hq])
  have restR : ∀ x ∈ (F ++ A) ++ (C ++ G), x ∈ segRegions sa ga pgt n pg h gh s.mem.g :=
    fun x hx ↦ memR x (.inl hx)
  -- The rest is apart from `o`.
  have restO : ∀ x ∈ (F ++ A) ++ (C ++ G), ∀ q ∈ o, Apart x.1 x.2 q.1 q.2 := by
    intro x hx q hq
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hPo x (by simpa using hx) q hq
    · exact Hints.apart_symm (hPoQ q (.inr hq) x (by simpa using hx))
  have restNotO : ∀ x ∈ (F ++ A) ++ (C ++ G), x ∉ o := fun x hx hxo ↦
    absurd (apart_self_pos (restO x hx x hxo)) (by have := oPos x hxo; omega)
  -- The rest is data memory.
  have restMapped : ∀ x ∈ (F ++ A) ++ (C ++ G), Mapped d x.1 x.2 := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact H.mapped x hx
    · exact (H.live x (by rw [hb]; simp [hx])).2.1
    · exact (H.live x (by rw [hb]; simp [hx])).2.1
    · exact (H.gLive x hx).2.1
  have restPos : ∀ x ∈ F ++ A ++ C, 0 < x.2 := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp only [F, List.mem_cons, pageRegs, List.mem_map] at hx
      rcases hx with rfl | rfl | rfl | ⟨i, -, rfl⟩
      · simp [segBytes]
      · simp [gpowBytes]
      · have := H.pagesPos; simp; omega
      · simp [cellBytes, pageCells]
    · exact H.pos x (by rw [hb]; simp [hx])
    · exact H.pos x (by rw [hb]; simp [hx])
  have solid : ∀ x ∈ (F ++ A) ++ (C ++ G), 0 < x.2 → Solid σ d o x := fun x hx hp ↦
    ⟨H.disj.1 x (restR x hx), hp, fun p hpx ↦
      ⟨H.notOwned p ⟨x, restR x hx, hpx⟩, mapped_byte (restMapped x hx) hpx⟩, restO x hx⟩
  have nwLive : ∀ b ∈ nw, b ∈ σ'.live := fun b hb ↦ (hlive b).2 (.inr hb)
  have nwNW : ∀ b ∈ nw, NoWrap b.1 b.2 := fun b hb ↦ hnwD.1 b hb
  -- A region apart from `o`, live in `σ'` when empty, is apart from the new blocks.
  have apartNew : ∀ x : Region, (0 < x.2 → Solid σ d o x) → (x.2 = 0 → x ∈ σ'.live) →
      (∀ q ∈ o, Apart x.1 x.2 q.1 q.2) → ∀ b ∈ nw, Apart x.1 x.2 b.1 b.2 := by
    intro x hsx hlx hxo b hbn
    rcases hfr with heq | hfresh
    · exact hxo b (heq ▸ hbn)
    · by_cases hx0 : 0 < x.2
      · exact (hsx hx0).apart_fresh oNW (nwNW b hbn) (hnwP b hbn) (hfresh b hbn)
      · have hne : x ≠ b := fun e ↦ by have := hnwP b hbn; rw [← e] at this; omega
        exact apart_of_pairwise hla.2.1 (hlx (by omega)) (nwLive b hbn) hne
  have gLive' : ∀ x ∈ G, x ∈ σ'.live := fun x hx ↦
    (hlive x).2 (.inl ⟨(H.gLive x hx).1, restNotO x (by simp [hx])⟩)
  have restNew : ∀ x ∈ (F ++ A) ++ (C ++ G), ∀ b ∈ nw, Apart x.1 x.2 b.1 b.2 := by
    intro x hx
    refine apartNew x (solid x hx) (fun h0 ↦ ?_) (restO x hx)
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact absurd (restPos x (by simp [hx])) (by omega)
    · exact absurd (restPos x (by simp [hx])) (by omega)
    · exact absurd (restPos x (by simp [hx])) (by omega)
    · exact gLive' x hx
  -- Not the runtime's after.
  have notOwnSolid : ∀ x, Solid σ d o x → ∀ p, InRange x.1 x.2 p → ¬ σ'.own p := by
    intro x hx p hp ho
    rcases hown p ho with h' | h' | h'
    · exact (hx.byte p hp).1 h'
    · have := (hx.byte p hp).2; simp_all
    · exact not_inRegions_of_apart hx.nw oNW hx.apart hp h'
  -- What the call did not own or get stays mapped.
  have keepSolid : ∀ x, Solid σ d o x → Mapped d' x.1 x.2 := fun x hx i hi ↦ by
    have hp : InRange x.1 x.2 (x.1 + BitVec.ofNat 64 i) := inRange_off0 hi
    exact hk _ (fun h' ↦ h'.elim (hx.byte _ hp).1 (not_inRegions_of_apart hx.nw oNW hx.apart hp)) (hx.byte _ hp).2
  have inRange0 : ∀ {x : Region} {p : BitVec 64}, InRange x.1 x.2 p → 0 < x.2 := fun hp ↦ by
    unfold InRange at hp; omega
  have unoff : ∀ (a p : BitVec 64), a + BitVec.ofNat 64 (p - a).toNat = p := fun a p ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have notOwnLive : ∀ x ∈ σ'.live, ∀ p, InRange x.1 x.2 p → ¬ σ'.own p := fun x hx p hp ↦ by
    have := hla.1 x hx _ hp
    rwa [unoff] at this
  -- The new tables' blocks are live.
  have liveH' : ∀ b ∈ h'.blocks, b ∈ σ'.live := by
    intro b hbm
    rw [hb'] at hbm
    simp only [List.mem_append] at hbm
    rcases hbm with (hbm | hbm) | hbm
    · exact (hlive b).2 (.inl ⟨(H.live b (by rw [hb]; simp [hbm])).1, restNotO b (by simp [hbm])⟩)
    · exact nwLive b hbm
    · exact (hlive b).2 (.inl ⟨(H.live b (by rw [hb]; simp [hbm])).1, restNotO b (by simp [hbm])⟩)
  -- `TABLE` and its blocks.
  have hT := H.table
  have tabSolid : Solid σ d o (addrOf tableLabel, tableBytes) :=
    ⟨hT.2.1, by simp [tableBytes], fun p hp ↦ ⟨hT.2.2.1 p ⟨_, List.mem_cons_self, hp⟩, mapped_byte hT.1 hp⟩,
      fun q hq ↦ Hints.apart_symm (H.offTable q (oR q hq)).1⟩
  -- The constants.
  obtain ⟨hlk, hfrob, hfa⟩ := O.consts
  obtain ⟨hvt, hvo⟩ := O.vtable
  have lkSolid : ∀ l ∈ lookupLabels, Solid σ d o (addrOf l, 16) := fun l hl ↦
    ⟨(hlk l hl).2.2.1, Nat.succ_pos _, fun p hp ↦ ⟨by
        have := (hlk l hl).2.2.2.2 _ hp
        rwa [unoff] at this,
      mapped_byte (fun i hi ↦ by rw [(hlk l hl).1 i (by simpa [Field.Inv.spillBytes] using hi)]; rfl) hp⟩,
      fun q hq ↦ (H.consts q (oR q hq)).1 l hl⟩
  have frobSolid : Solid σ d o (addrOf Field.Inv.frobLabel, 6144) :=
    ⟨hfa.1, Nat.succ_pos _, fun p hp ↦ ⟨by
        have := hfa.2.2 _ hp
        rwa [unoff] at this,
      mapped_byte (frob_mapped hfrob.1) hp⟩, fun q hq ↦ (H.consts q (oR q hq)).2.1⟩
  have errSolid : Solid σ d o (errnoSlot, 8) :=
    ⟨hfrob.2.1.2.1, Nat.succ_pos _, fun p hp ↦ ⟨by
        have := hfrob.2.1.2.2.2 _ hp
        rwa [unoff] at this,
      mapped_byte hfrob.2.1.1 hp⟩, fun q hq ↦ (H.consts q (oR q hq)).2.2⟩
  have vtSolid : Solid σ d o (addrOf vtableLabel + 32#64, 8) :=
    ⟨hvt.2, Nat.succ_pos _, fun p hp ↦ ⟨by
        have := hvo.2.2 _ hp
        rwa [unoff] at this,
      mapped_byte hvt.1.1 hp⟩, fun q hq ↦ H.vtable q (oR q hq)⟩
  have solidNew : ∀ x, Solid σ d o x → ∀ b ∈ nw, Apart x.1 x.2 b.1 b.2 := fun x hx ↦
    apartNew x (fun _ ↦ hx) (fun h0 ↦ absurd hx.pos (by omega)) hx.apart
  -- Membership in the new regions.
  have memR' : ∀ x ∈ segRegions sa ga pgt n pg h' gh s'.mem.g,
      x ∈ (F ++ A) ++ (C ++ G) ∨ x ∈ nw := fun x hx ↦ by
    rw [hR', List.mem_append, List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact .inl (List.mem_append_left _ h1)
    · exact .inr h2
    · exact .inl (List.mem_append_right _ h3)
  refine {
    full := full
    pageCount := by rw [hmem]; exact H.pageCount
    page := fun i hi ↦ WordAt.of_agree (H.page i hi)
      ((AgreeAt.of_inRange (d := d) (d' := d') fun p hp ↦ hag p (.inl hp)).sub (o := 8 * i) (by omega))
    mapped := fun r hr ↦ keepSolid r (solid r (List.mem_append_left _ (List.mem_append_left _ hr))
      (restPos r (List.mem_append_left _ (List.mem_append_left _ hr))))
    cells := by rw [hmem]; exact hcells
    live := fun b hbm ↦ ⟨liveH' b hbm, (hla.2.2 b (liveH' b hbm)).1, (hla.2.2 b (liveH' b hbm)).2.1⟩
    gpow := by
      rw [hg]
      exact GPowAt.of_agree H.gpow fun p hp ↦ hag p (by
        rcases hp with hp | hp
        · exact .inr (.inl hp)
        · exact .inr (.inr (.inl hp)))
    inv := by rw [hg]; exact H.inv
    gLive := by
      rw [hg]
      exact fun b hbm ↦ ⟨gLive' b hbm, (hla.2.2 b (gLive' b hbm)).1, (H.gLive b hbm).2.2⟩
    table := by
      have h1 := DlogTableAt.of_agree hT fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp))))
      obtain ⟨hmap, hnw, -, hgot, hw⟩ := h1
      refine ⟨hmap, hnw, fun p ⟨r, hr, hp⟩ ↦ ?_, hgot, ?_⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact notOwnSolid _ tabSolid p hp
      · cases htb : tb with
        | none => rw [htb] at hw; exact hw
        | some x =>
          rw [htb] at hw
          obtain ⟨hw0, hgp, hgi, hbl, hdj⟩ := hw
          refine ⟨hw0, hgp, hgi, fun y hy ↦ ⟨?_, (hbl y hy).2⟩, hdj⟩
          refine (hlive y).2 (.inl ⟨(hbl y hy).1, fun hyo ↦ ?_⟩)
          have := (H.offTable y (oR y hyo)).2 x htb y hy
          exact absurd (apart_self_pos this) (by have := oPos y hyo; omega)
    disj := by rw [hR']; exact disjoint_replace hdisj hnwD restNew
    notOwned := by
      intro p ⟨x, hx, hpx⟩
      rcases memR' x hx with hx | hx
      · exact notOwnSolid x (solid x hx (inRange0 hpx)) p hpx
      · exact notOwnLive x (nwLive x hx) p hpx
    got := fun x hx ↦ by
      rcases memR' x hx with hx | hx
      · exact H.got x (restR x hx)
      · exact hgs.2.1 x (nwLive x hx)
    offTable := fun x hx ↦ by
      rcases memR' x hx with hx | hx
      · exact H.offTable x (restR x hx)
      · refine ⟨Hints.apart_symm (solidNew _ tabSolid x hx), fun y hy b hb ↦ ?_⟩
        have hTy := hT.2.2.2.2
        rw [hy] at hTy
        have hbl : b ∈ σ.live := (hTy.2.2.2.1 b hb).1
        have hbo : b ∉ o := fun hbo ↦ by
          have := (H.offTable b (oR b hbo)).2 y hy b hb
          exact absurd (apart_self_pos this) (by have := oPos b hbo; omega)
        have hbnw : NoWrap b.1 b.2 := hTy.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)
        refine Hints.apart_symm (apartNew b (fun hpos ↦ ⟨hbnw, hpos, fun p hp ↦ ⟨?_, ?_⟩,
          fun q hq ↦ Hints.apart_symm ((H.offTable q (oR q hq)).2 y hy b hb)⟩)
          (fun _ ↦ (hlive b).2 (.inl ⟨hbl, hbo⟩))
          (fun q hq ↦ Hints.apart_symm ((H.offTable q (oR q hq)).2 y hy b hb)) x hx)
        · have := O.rt.2.2.1.1 b hbl _ hp
          rwa [unoff] at this
        · exact mapped_byte (O.rt.2.2.1.2.2 b hbl).1 hp
    empty := fun c hc ↦ by
      obtain ⟨hnw, hm, hco, hgt, hap, hot, hby⟩ := H.empty c (hemp c hc)
      have cSolid : Solid σ d o (c, 16) := ⟨hnw, Nat.succ_pos _, fun p hp ↦
        ⟨hco p ⟨_, List.mem_cons_self, hp⟩, mapped_byte hm hp⟩, fun q hq ↦ hap q (oR q hq)⟩
      refine ⟨hnw, keepSolid _ cSolid, fun p ⟨r, hr, hp⟩ ↦ ?_, hgt, fun x hx ↦ ?_, hot,
        BytesAt.agree hby (by
          simpa using AgreeAt.of_inRange (d := d) (d' := d') (a := c) (n := 16) fun p hp ↦
            hag p (.inr (.inr (.inr (.inr ⟨c, hc, hp⟩)))))⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact notOwnSolid _ cSolid p hp
      · rcases memR' x hx with hx | hx
        · exact hap x (restR x hx)
        · exact solidNew _ cSolid x hx
    pos := fun b hbm ↦ by
      rw [hb'] at hbm
      simp only [List.mem_append] at hbm
      rcases hbm with (hbm | hbm) | hbm
      · exact H.pos b (by rw [hb]; simp [hbm])
      · exact hnwP b hbm
      · exact H.pos b (by rw [hb]; simp [hbm])
    caps := hcaps
    pagesPos := H.pagesPos
    consts := fun x hx ↦ by
      rcases memR' x hx with hx | hx
      · exact H.consts x (restR x hx)
      · exact ⟨fun l hl ↦ solidNew _ (lkSolid l hl) x hx, solidNew _ frobSolid x hx, solidNew _ errSolid x hx⟩
    vtable := fun x hx ↦ by
      rcases memR' x hx with hx | hx
      · exact H.vtable x (restR x hx)
      · exact solidNew _ vtSolid x hx
    vtableOff := H.vtableOff }

end swap

end

end ProverX64V3Clmul.Execute.SegWalk
