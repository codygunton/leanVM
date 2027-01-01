module

public import ProverX64V3Clmul.Execute.GrowLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.MemPost
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Pages

/-!
# `Mem::reserve` (x86-64): its loop as `Mem::grow`'s

`Mem::reserve`'s loop, inlined, is `Mem::grow`'s: `calloc` of a page, `grow_one` where the page table is full, the page's
push. What `Mem::grow`'s run keeps (`Grow.Carry`) is stated from an entry machine, so the loop here has a virtual one
(`resM`): RDI the `Mem`, RSI `used - 1`, RSP `48` above the RSP of the loop's calls, and the five registers that
`Mem::grow` would have pushed as the frame's first 40 bytes hold them.

- `resPre0`, `resPre`: a call's precondition on the `Mem` there and `Mem::grow`'s;
- `resCarry`: what the run keeps, at its start;
- `Grow.Carry.memPost`: the pages pushed, as a run on the `Mem`; `carry_frame`: the frame's bytes stay.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions NotOwned VecHdr BlocksLive)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.Swap (MemCallPre0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off)
open ProverX64V3Clmul.Execute.Grow (Carry GrowPre growFrame saved)

@[expose] public section

/-- The frame's word at `o`. -/
def frW [Kraken.Labels] (c : Ctx) (d : DataMem) (o : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (c.R + BitVec.ofNat 64 o) 8)

/-- **The virtual entry of `Mem::reserve`'s loop**, `u` the `Mem`'s `used`. -/
def resM [Kraken.Labels] (c : Ctx) (d : DataMem) (u : Nat) : MachineData :=
  { c.virt d with regs := (((((((c.m0.regs.set64 .rsp (c.R + 40#64)).set64 .rdi c.ma).set64 .rsi (BitVec.ofNat 64 (u -
      1))).set64
      .rbx (frW c d 0)).set64 .r12 (frW c d 8)).set64 .r13 (frW c d 16)).set64 .r14 (frW c d 24)).set64 .r15 (frW c d 32) }

end

public section

section
variable [Kraken.Labels] {c : Ctx} {d : DataMem} {u : Nat}

theorem resM_rsp : rspOf (resM c d u) = c.R + 40#64 := rfl
theorem resM_rdi : reg (resM c d u) .rdi = c.ma := rfl
theorem resM_rsi : reg (resM c d u) .rsi = BitVec.ofNat 64 (u - 1) := rfl

theorem resM_base : stackBelow (resM c d u) growFrame = c.R - 8#64 := by
  show c.R + 40#64 - BitVec.ofNat 64 48 = _
  bv_omega

/-- The virtual entry's pushes, by their offset from the frame. -/
theorem resM_saved : ∀ x ∈ saved, ∃ o, o + 8 ≤ 40 ∧
    stackBelow (resM c d u) growFrame + BitVec.ofNat 64 x.1 = c.R + BitVec.ofNat 64 o ∧
    reg (resM c d u) x.2 = frW c d o := by
  intro x hx
  rw [resM_base]
  simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by bv_omega, rfl⟩
  · exact ⟨8, by decide, by bv_omega, rfl⟩
  · exact ⟨16, by decide, by bv_omega, rfl⟩
  · exact ⟨24, by decide, by bv_omega, rfl⟩
  · exact ⟨32, by decide, by bv_omega, rfl⟩

end

section
variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem} {u n : Nat} {hm : MemHdrs}
  {x : Mem GPow} {hv : VecHdr} {ps : List (BitVec 64)} {d' : MachineData}

/-- **The virtual entry's stack** is the lower part of the body's. -/
theorem res_stack (hso : Sofar c σ lv tb d) :
    rspOf (resM c d u) - BitVec.ofNat 64 (c.S + walkFrame + growFrame) = rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame) ∧
      c.S + walkFrame + growFrame + 8 ≤ c.S + segRunFrame ∧
      (rspOf (resM c d u)).toNat = (rspOf c.m0).toNat - 2400 := by
  obtain ⟨-, -, hR, h1, h2⟩ := hso.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h2
  have hR40 : (rspOf (resM c d u)).toNat = (rspOf c.m0).toNat - 2400 := by
    rw [resM_rsp, BitVec.toNat_add, hR]
    simp only [BitVec.toNat_ofNat]
    omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, by unfold growFrame; omega, hR40⟩
  rw [KeccakGkr.toNat_sub_of_le (by rw [hR40]; unfold growFrame; omega), KeccakGkr.toNat_sub_of_le h1, hR40]
  unfold growFrame
  omega

/-- What is apart from the body's stack is apart from the virtual entry's. -/
theorem res_apart (hso : Sofar c σ lv tb d) {a : BitVec 64} {k : Nat}
    (h : Apart a k (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8)) :
    Apart a k (rspOf (resM c d u) - BitVec.ofNat 64 (c.S + walkFrame + growFrame)) (c.S + walkFrame + growFrame + 8) := by
  obtain ⟨e, h1, -⟩ := res_stack (u := u) hso
  rw [e]
  unfold Apart at h ⊢
  omega

/-- The virtual entry's stack is the body's. -/
theorem res_scratchRet (hso : Sofar c σ lv tb d) {p : BitVec 64}
    (h : scratchRet (resM c d u) (c.S + walkFrame + growFrame) p) : scratchRet c.m0 (c.S + segRunFrame) p := by
  obtain ⟨e, h1, -⟩ := res_stack (u := u) hso
  unfold scratchRet at h ⊢
  rw [e] at h
  unfold InRange at h ⊢
  omega

theorem res_scratch (hso : Sofar c σ lv tb d) {p : BitVec 64}
    (h : scratch (resM c d u) (c.S + walkFrame + growFrame) p) : scratch c.m0 (c.S + segRunFrame) p := by
  obtain ⟨e, h1, -⟩ := res_stack (u := u) hso
  unfold scratch at h ⊢
  rw [e] at h
  unfold InRange at h ⊢
  omega

/-- RSP at the virtual entry is `8` modulo `16`. -/
theorem resM_al (hso : Sofar c σ lv tb d) (h : (rspOf c.m0).toNat % 16 = 8) : (rspOf (resM c d u)).toNat % 16 = 8 := by
  obtain ⟨-, h1, h2⟩ := res_stack (u := u) hso
  have hn := hso.toNats
  have hfe := segRunFrame_eq
  rw [h2]
  omega

/-- **A call's precondition on the `Mem`** at the virtual entry, from the one at the body's stack. -/
theorem resPre0 (hso : Sofar c σ lv tb d) (P : MemCallPre c.rt (c.S + segRunFrame) σ c.ma hm x tb (c.virt d)) :
    MemCallPre0 c.rt (c.S + walkFrame + growFrame) σ (reg (resM c d u) .rdi) hm x tb (resM c d u) := by
  obtain ⟨hl, hf, hfa⟩ := P.consts
  have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ (c.virt d) (c.S + segRunFrame) a k →
      ConstArea σ (resM c d u) (c.S + walkFrame + growFrame) a k := fun h ↦ ⟨h.1, res_apart hso h.2.1, h.2.2⟩
  obtain ⟨-, h1, h2⟩ := res_stack (u := u) hso
  obtain ⟨hst, hinv, hla, hsc, hgs, hgo⟩ := P.rt
  obtain ⟨hs1, hs2, hs3⟩ := hst
  have hs1' : c.S + segRunFrame ≤ (rspOf c.m0).toNat := hs1
  have hs2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := hs2
  have hfe := segRunFrame_eq
  have P0 := P.pre0
  exact {
    full := P0.full
    rt := by
      refine ⟨⟨by rw [h2]; unfold growFrame; omega, by rw [h2]; omega, fun i hi ↦ ?_⟩, hinv, hla,
        fun p hp ↦ hsc p (res_scratchRet hso hp), hgs, fun l hl i hi hp ↦ hgo l hl i hi (res_scratchRet hso hp)⟩
      exact hso.stack_mapped (res_scratchRet hso (inRange_off0 hi))
    df := P0.df
    consts := ⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, hca (hl l hlm).2.2⟩,
      ⟨hf.1, ⟨hf.2.1.1, hca hf.2.1.2⟩, hf.2.2⟩, hca hfa⟩
    vtable := ⟨P0.vtable.1, hca P0.vtable.2⟩
    tableOff := ⟨res_apart hso P0.tableOff.1, fun g e b hb ↦ res_apart hso (P0.tableOff.2 g e b hb)⟩
    stack := fun r hr ↦ res_apart hso (P0.stack r hr)
    emptyStack := fun h ↦ res_apart hso (P0.emptyStack h)
    mapped := P0.mapped
    live := P0.live
    table := P0.table
    disj := P0.disj
    notOwned := P0.notOwned
    got := P0.got
    offTable := P0.offTable
    constsOff := P0.constsOff
    vtableOff := P0.vtableOff
    pos := P0.pos
    liveOff := P0.liveOff
    empty := P0.empty }

/-- **`Mem::grow`'s precondition** at the virtual entry. -/
theorem resPre (P : MemCallPre0 c.rt (c.S + walkFrame + growFrame) σ (reg (resM c d u) .rdi) hm x tb (resM c d u))
    (h16 : (rspOf (resM c d u)).toNat % 16 = 8) (hu : u ≤ 2 ^ 62) : GrowPre c.rt (c.S + walkFrame) σ hm.pt x.pages (resM c d u) := by
  -- all but RSI's bound as at an entry with `used` `1`
  have P1 : MemCallPre0 c.rt (c.S + walkFrame + growFrame) σ (reg (resM c d 1) .rdi) hm x tb (resM c d 1) :=
    ⟨P.full, P.rt, P.df, P.consts, P.vtable, P.tableOff, P.stack, P.emptyStack, P.mapped, P.live, P.table, P.disj,
        P.notOwned,
      P.got, P.offTable, P.constsOff, P.vtableOff, P.pos, P.liveOff, P.empty⟩
  have h := Swap.growPre P1 h16 (by
    rw [resM_rsi]
    decide)
  exact ⟨h.rt, h.df, h.mem, h.memNoWrap, h.memStack, h.memOwn, h.memGot, h.memLive, h.hdr, h.lenW, h.le, h.cap, h.live,
    h.blockStack, by
      rw [resM_rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega⟩

/-- The words that `Mem::grow` would have pushed are the frame's. -/
theorem res_saves (hso : Sofar c σ lv tb d) : ∀ y ∈ saved,
    WordAt d (stackBelow (resM c d u) growFrame + BitVec.ofNat 64 y.1) 8 (reg (resM c d u) y.2).toNat := fun y hy ↦ by
  obtain ⟨o, ho, e1, e2⟩ := resM_saved (c := c) (d := d) (u := u) y hy
  rw [e1, e2]
  refine ⟨fun i hi ↦ hso.stack_mapped (hso.frame_stack (hso.frame_hi (inRange_off (show o + i < 2448 by omega)))), ?_⟩
  unfold frW
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Runtime.LibcWitness.wordOf_lt _ _)]

/-- **What the run keeps, at its start.** -/
theorem resCarry (hso : Sofar c σ lv tb d)
    (P : MemCallPre0 c.rt (c.S + walkFrame + growFrame) σ (reg (resM c d u) .rdi) hm x tb (resM c d u))
    (h16 : (rspOf (resM c d u)).toNat % 16 = 8) (hx : x.used = u) (h0 : 0 < u) (hu : u ≤ 2 ^ 62) :
    Carry c.rt (c.S + walkFrame) σ hm.pt x.pages (resM c d u) 0 σ hm.pt [] (resM c d u) := by
  have h := resPre P h16 hu
  refine
    { fr := KeccakGkr.Frame.refl h.rt
      saves := res_saves hso
      ret := fun _ _ ↦ rfl
      used := ?_
      hdr := h.hdr
      lenW := h.lenW
      le := h.le
      cap := h.cap
      live := h.live
      old := fun i hi ↦ ?_
      nle := Nat.le_refl 0
      ents := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      pages := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      liveIff := fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      fresh := fun b hb hb' ↦ absurd hb hb'
      pagesFresh := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      memOwn := h.memOwn
      memLive := h.memLive
      blockStack := h.blockStack
      blk := fun q hq ↦ .inr (.inr hq)
      pageNe := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      nodup := List.nodup_nil
      form := .inl rfl }
  · have hw := P.full.mem.used
    rw [hx] at hw
    rw [resM_rsi, show (BitVec.ofNat 64 (u - 1) + 1#64 : BitVec 64) = BitVec.ofNat 64 u by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel h0],
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hw
  · simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    have hle := h.le
    have hc : hm.pt.cap ≠ 0 := fun hc ↦ by
      rw [hc] at hle
      simp at hle
      omega
    have hb : (hm.pt.ptr, 8 * hm.pt.cap.toNat) ∈ hm.pt.block 8 := by
      simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((h.live _ hb).2.1 i (by dsimp only; omega))
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hy, Option.getD_some]
  · by_cases hb' : b ∈ hm.pt.block 8
    · exact .inr (.inl hb')
    · exact .inl ⟨hb, hb'⟩
  · rcases hb with ⟨hb, -⟩ | hb | hb
    · exact hb
    · exact (h.live b hb).1
    · simp at hb

/-- **The pages pushed, as a run on the `Mem`**, from the virtual entry to memory `d'`. -/
theorem carry_memPost (P : MemCallPre0 c.rt (c.S + walkFrame + growFrame) σ (reg (resM c d u) .rdi) hm x tb (resM c d u))
    (hx : x.used = u) (h0 : 0 < u) (hu : u ≤ 2 ^ 62) (hlk : ∀ c, ∀ q ∈ x.links c, q < x.used)
    (C : Carry c.rt (c.S + walkFrame) σ hm.pt x.pages (resM c d u) n σ' hv ps d') (hn : ps.length = n) (hpos : 0 < n) :
    MemCallPost c.rt (c.S + walkFrame + growFrame) σ (reg (resM c d u) .rdi) hm x tb { x with pages := x.pages + ps.length }
      (fun _ ↦ False) [] (fun _ _ ↦ True) (resM c d u) { resM c d u with dmem := d'.dmem } := by
  obtain ⟨hk, hinv, hla, hso, hown, hgs⟩ := C.fr
  refine Swap.pagesPush P hlk (σ' := σ') (h' := hv) (ps := ps) ⟨⟨fun _ _ ↦ rfl, fun p hn hm ↦ ?_⟩, hinv, hla,
    fun p hp ↦ hso p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩ C.liveIff C.memOwn P.df C.nodup (fun p hp ↦ ?_)
    (fun q ⟨b, hb, hq⟩ ↦ ?_) ?_ C.hdr (by rw [hn]; exact C.lenW) (by rw [hn]; exact C.le) C.cap C.form (by omega) C.old
    fun i hi ↦ ⟨C.ents i hi (by omega), (C.pages i hi).2⟩
  · by_cases hh : InRange (reg (resM c d u) .rdi) 24 p
    · exact C.hdr_mapped hh
    · refine hk p ?_ hm
      rintro (h' | h' | h' | h' | h')
      · exact hn (.inl h')
      · exact hh (Nat.lt_of_lt_of_le h' (by decide))
      · exact hn (.inr h')
      · exact hn (.inl h')
      · exact KeccakGkr.not_isNone_of_isSome hm h'
  · rcases h' with h' | (h' | h' | h' | h' | h' | h' | h') | (h' | h' | h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl (.inl h')))
    · exact .inr (.inr (.inl (.inr (.inl h'))))
    · exact .inr (.inr (.inl (.inl (Nat.lt_of_lt_of_le h' (by decide)))))
    · exact .inr (.inr (.inl (.inr (.inr h'))))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl (.inl (Nat.lt_of_lt_of_le h' (by decide)))))
    · exact .inr (.inr (.inl (.inr (.inr h'))))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inr h'))
  · rcases hown p hp with h' | h' | h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl (Nat.lt_of_lt_of_le h' (by decide))))
    · exact .inr (.inr (.inr (.inr h')))
    · exact .inl h'
    · exact .inr (.inl h')
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact C.pageNe i hi
  · rcases List.mem_append.1 hb with hb | hb
    · exact C.blk q ⟨b, hb, hq⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have := C.pagesFresh i hi _ hq
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · have := C.used
    rw [resM_rsi, show (BitVec.ofNat 64 (u - 1) + 1#64 : BitVec 64) = BitVec.ofNat 64 u by
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.sub_add_cancel h0],
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    rw [hx]
    exact this

/-- **The frame's bytes stay**: the first 48 as what `Mem::grow` keeps of its stack, the others off the virtual stack. -/
theorem carry_frame (hso : Sofar c σ lv tb d)
    (P : MemCallPre c.rt (c.S + segRunFrame) σ c.ma hm x tb (c.virt d)) (hu : u ≤ 2 ^ 62)
    (C : Carry c.rt (c.S + walkFrame) σ hm.pt x.pages (resM c d u) n σ' hv ps d') {p : BitVec 64} (hp : InRange c.R 2448 p) :
    d'.dmem.get? p = d.get? p := by
  have h := resPre (resPre0 (u := u) hso P) (resM_al hso P.align) hu
  have hoff : ∀ {r : Region}, r ∈ memRegions c.ma hm x → ∀ q, InRange r.1 r.2 q → ¬ scratchRet c.m0 (c.S + segRunFrame) q :=
    fun hr q hq ↦ (P.pre0.region_ok hr hq).2.1
  have hs := hso.frame_stack (hso.frame_hi hp)
  have hgood := hso.stack_good hs
  -- eight kept bytes
  have h8 : ∀ {a : BitVec 64} {v : Nat}, WordAt d'.dmem a 8 v → WordAt d a 8 v → ∀ i < 8,
      d'.dmem.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun h1 h2 i hi ↦
    (ProverAsm.Runtime.WordAt.byte h1 hi).trans (ProverAsm.Runtime.WordAt.byte h2 hi).symm
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
  rcases Nat.lt_or_ge i 40 with h40 | h40
  · have key : ∀ y ∈ saved, ∀ o, stackBelow (resM c d u) growFrame + BitVec.ofNat 64 y.1 = c.R + BitVec.ofNat 64 o →
        o ≤ i → i < o + 8 → d'.dmem.get? (c.R + BitVec.ofNat 64 i) = d.get? (c.R + BitVec.ofNat 64 i) := fun y hy o e
            h1 h2 ↦ by
      have hw := C.saves y hy
      have hw0 := res_saves hso (u := u) y hy
      have := h8 hw hw0 (i - o) (by omega)
      rwa [e, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1] at this
    rw [resM_base] at key
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40)) with
      h' | h' | h' | h' | h'
    · exact key (8, .rbx) (by simp [saved]) 0 (by bv_omega) (by omega) (by omega)
    · exact key (16, .r12) (by simp [saved]) 8 (by bv_omega) (by omega) (by omega)
    · exact key (24, .r13) (by simp [saved]) 16 (by bv_omega) (by omega) (by omega)
    · exact key (32, .r14) (by simp [saved]) 24 (by bv_omega) (by omega) (by omega)
    · exact key (40, .r15) (by simp [saved]) 32 (by bv_omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge i 48 with h48 | h48
    · have := C.ret (i - 40) (by omega)
      rw [resM_rsp, BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add,
        Nat.add_sub_cancel' h40] at this
      exact this
    · -- off the virtual stack
      obtain ⟨-, -, hR, h1, h2⟩ := hso.toNats
      have hn := segRunFrame_eq
      unfold NoWrap at h2
      have hpn : (c.R + BitVec.ofNat 64 i).toNat = (rspOf c.m0).toNat - 2440 + i := by
        rw [KeccakGkr.toNat_add_of_lt (by omega), hR]
      have hgg : ¬ Grow.Gg σ hm.pt (resM c d u) (c.R + BitVec.ofNat 64 i) := by
        have hmem : ∀ {r : Region}, r ∈ memRegions c.ma hm x → ¬ InRange r.1 r.2 (c.R + BitVec.ofNat 64 i) := fun hr hin ↦
          hoff hr _ hin hs
        rintro (h' | ⟨b, hb, h'⟩ | h' | h')
        · exact hmem List.mem_cons_self (Nat.lt_of_lt_of_le h' (by decide : 16 ≤ memBytes))
        · exact hmem (List.mem_cons_of_mem _ (mem_blocks_pt hb)) h'
        · exact hgood.1 h'
        · exact KeccakGkr.not_isNone_of_isSome hgood.2 h'
      refine C.fr.2.2.2.1 _ fun h' ↦ ?_
      rcases h' with h' | (h' | h' | h' | h') | h' | h'
      · exact hgood.1 h'
      · obtain ⟨-, -, h3⟩ := res_stack (u := u) hso
        rw [KeccakGkr.scratch_iff h.rt.1.1, h3] at h'
        omega
      · exact hoff List.mem_cons_self _ (Nat.lt_of_lt_of_le h' (by decide : 24 ≤ memBytes)) hs
      · exact hoff List.mem_cons_self _ (inRange_of_off (o := 736) (k := 8) P.pre0.noWrap (by decide : 736 + 8 ≤
          memBytes) h') hs
      · exact hgg h'
      · exact hgg h'
      · exact KeccakGkr.not_isNone_of_isSome hgood.2 h'

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
