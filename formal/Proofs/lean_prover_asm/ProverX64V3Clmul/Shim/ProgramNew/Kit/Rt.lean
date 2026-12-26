module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit.Fresh
public import ProverAsm.Runtime.Hole

/-!
# `Program::new`: the runtime across its writes and calls

Shared by the phases' steps (lifted from the IV phase's proof; the names keep its namespace).

`RtIn`'s body at a runtime state `σ` (`RtB`), across

- writes to the stack or to blocks the function holds and `TABLES` does not (`RtB.write`);
- an allocation (`RtB.alloc`, `RtB.null`) and a `free` of a block the function holds
  (`RtB.free`), from the callee's `RtPost` (`rt_after`: the runtime's state and `TABLES`).

`base_byte`: a byte of a `mk` cut's first eleven regions is none handed out and none of a callee's
stack; so a runtime call from such a cut is a `CallEff` (`rt_callEff`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-- `RtIn`'s body at the runtime state `σ`. -/
def RtB [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (nb : List HeapBlock)
    (σ : RtState) (d : MachineData) : Prop :=
  ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d ∧ GPowTablesAt σ d.dmem ∧ KeepsLive σ0 σ ∧
    NewLiveIn σ0 σ d.dmem nb ∧ Owned σ0 m0 σ nb ∧ NewFrom σ0 m0 σ ∧ (∀ b ∈ nb, b ∉ gPowBlocks d.dmem) ∧
    TabFrom σ0 m0 d.dmem ∧ HoleKept m0 d

theorem rtIn_iff [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData}
    {nb : List HeapBlock} {d : MachineData} :
    RtIn rt σ0 m0 nb d ↔ d.df = false ∧ ∃ σ, RtB rt σ0 m0 nb σ d := Iff.rfl

/-- The scratch stack is on the call's stack. -/
theorem scratch_sub {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) :
    scratchRet m S a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- A byte in the `n` bytes from `x`, by its offset. -/
theorem inRange_cases {x a : BitVec 64} {n : Nat} (hnw : NoWrap x n) (h : InRange x n a) :
    ∃ i < n, a = x + BitVec.ofNat 64 i := by
  rw [inRange_iff hnw] at h
  exact addr_of_range h.1 h.2

/-- A byte in the `n` bytes from `x` is the `i`th. -/
theorem inRange_self {x : BitVec 64} {n i : Nat} (hnw : NoWrap x n) (hi : i < n) :
    InRange x n (x + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The blocks of a runtime state whose live blocks are pairwise apart and nonempty are distinct. -/
theorem live_nodup {σ : RtState} {d : DataMem} (h : LiveApart σ d) : σ.live.Nodup :=
  h.2.1.imp_of_mem fun {a b} ha _ hab he => by
    subst he
    have := (h.2.2 a ha).2.2.2.2.1
    unfold Apart at hab
    omega

section
variable [Kraken.Labels]

/-- **`TABLES` at another runtime state**, its 56 bytes none of its memory, its buffers live. -/
theorem GPowTablesAt.relive {σ σ' : RtState} {d : DataMem} (h : GPowTablesAt σ d)
    (hown : ∀ i < 56, ¬σ'.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hl : ∀ b ∈ gPowBlocks d, b ∈ σ'.live) : GPowTablesAt σ' d := by
  have hmem : ∀ b ∈ σ.live, b ∈ gPowBlocks d → b ∈ σ'.live := fun b _ hb => hl b hb
  refine ⟨hown, ?_⟩
  obtain ⟨-, h⟩ := h
  unfold GPowTablesMem at h ⊢
  obtain ⟨hmap, hnw, hal, hst⟩ := h
  refine ⟨hmap, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hk2⟩
  · exact .inl h3
  · refine .inr ⟨h0, fun j hj => ?_⟩
    obtain ⟨buf, cap, hc, hp, hlen, hcap, hlive, hks⟩ := hk2 j hj
    refine ⟨buf, cap, hc, hp, hlen, hcap, hmem _ hlive ?_, hks⟩
    have hw0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 := h0.2
    have hwp := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have hwc := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    simp only [gPowBlocks, TablesBuilt, hw0, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨j, hj, by rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩

end

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- A callee's scratch stack, its RSP `fsz` below the entry's, is the function's outer memory. -/
theorem scratch_out (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {d : MachineData} (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64}
    (h : scratch d Sc a) : Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  refine .inr ?_
  unfold scratch at h
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack is on the function's call's stack. -/
theorem scratch_m0 (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {d : MachineData} (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64}
    (h : scratch d Sc a) : scratchRet m0 S a :=
  scratch_call hpre hS hrsp (scratch_sub h)

omit [Host] in
/-- A fresh byte is the outer memory or was not data memory. -/
theorem Fresh.out {a : BitVec 64} (h : Fresh σ0 m0 a) : Out σ0 S m0 a ∨ Unm m0 a :=
  h.elim (fun h => .inl (.inl h)) .inr

omit [Host] in
/-- A byte not data memory after a call from the function was not at the entry. -/
theorem unm_of {d : MachineData} (hk : Kept m0.dmem d.dmem) {a : BitVec 64}
    (h : (d.dmem.get? a).isNone) : Unm m0 a := by
  unfold Unm
  cases h0 : m0.dmem.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-! ## The runtime after a call -/

/-- **The runtime and `TABLES` after a runtime call** from the function (its RSP `fsz` below the
entry's), which gave the runtime `G` (none of `TABLES`' bytes and buffers): `TABLES` unchanged,
its buffers still live. -/
theorem rt_after (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {σ1 σ2 : RtState} {G : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ1 d1) (htab : GPowTablesAt σ1 d1.dmem)
    (hnf : NewFrom σ0 m0 σ1) (hk0 : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hpost : RtPost rt Sc σ1 σ2 G d1 d2)
    (hown : ∀ a, σ2.own a → Fresh σ0 m0 a)
    (hGt : ∀ i < 56, ¬G (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hGb : ∀ b ∈ gPowBlocks d1.dmem, ∀ i < b.2, ¬G (b.1 + BitVec.ofNat 64 i))
    (hlb : ∀ b ∈ gPowBlocks d1.dmem, b ∈ σ2.live) :
    ProverAsm.Bus.X64.RtAt rt σ0 m0 σ2 d2 ∧ GPowTablesAt σ2 d2.dmem ∧
      gPowBlocks d2.dmem = gPowBlocks d1.dmem := by
  obtain ⟨hsv, hinv, hla, hso, -, hgot⟩ := hpost
  have ht56 : ∀ i < 56, d2.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d1.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi => by
    have hm := (tables_safe hpre hi).1
    refine hso _ fun h => ?_
    rcases h with h | h | h | h
    · exact (hrt.2.2 _ h).elim hm.2.1 hm.not_unm
    · exact hm.2.2 (scratch_m0 hpre hS hrsp h)
    · exact hGt i hi h
    · exact hm.not_unm (unm_of hk0 h)
  have hbuf : ∀ b ∈ gPowBlocks d1.dmem, ∀ i < b.2,
      d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi => hso _ fun h => by
      have hl := gPowBlocks_live htab hb
      rcases h with h | h | h | h
      · exact hrt.2.1.1.1 b hl i hi h
      · exact live_off_stack hpre hnf hl hi (scratch_m0 hpre hS hrsp h)
      · exact hGb b hb i hi h
      · have := (hrt.2.1.1.2.2 b hl).1 i hi
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hgb := gPowBlocks_frame ht56
  refine ⟨⟨hinv, ⟨hla, hgot.1, hgot.2.1.trans hrt.2.1.2.2.1, hgot.2.2.trans hrt.2.1.2.2.2⟩, hown⟩, ?_, hgb⟩
  refine GPowTablesAt.relive (gPowTablesAt_frame htab hsv.2 ht56 hbuf) (fun i hi h => ?_)
    (by rw [hgb]; exact hlb)
  have hm := (tables_safe hpre hi).1
  exact (hown _ h).elim hm.2.1 hm.not_unm

/-- **An allocation that failed**: the live blocks as they were. -/
theorem RtB.null (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {nb : List HeapBlock} {σ1 σ2 : RtState} {d1 d2 : MachineData} (h : RtB rt σ0 m0 nb σ1 d1)
    (hk0 : Kept m0.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hpost : RtPost rt Sc σ1 σ2 (fun _ ↦ False) d1 d2) (hl : σ2.live = σ1.live)
    (hh : HoleKept d1 d2) :
    RtB rt σ0 m0 nb σ2 d2 := by
  obtain ⟨hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := h
  have hown : ∀ a, σ2.own a → Fresh σ0 m0 a := fun a ho => by
    rcases hpost.2.2.2.2.1 a ho with h | h | h
    · exact hrt.2.2 a h
    · exact .inr (unm_of hk0 h)
    · exact h.elim
  obtain ⟨hrt2, htab2, hgb⟩ := rt_after hpre hS hrt htab hnf hk0 hrsp hpost hown
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fun b hb => hl ▸ gPowBlocks_live htab hb)
  refine ⟨hrt2, htab2, fun b hb => hl ▸ hkl b hb, fun b hb hb0 => ?_,
    ⟨how.1, fun b hb => ⟨(how.2 b hb).1, hl ▸ (how.2 b hb).2.1, (how.2 b hb).2.2⟩⟩,
    fun b hb => hnf b (hl ▸ hb), fun b hb => by rw [hgb]; exact hnt b hb,
    by unfold TabFrom; rw [hgb]; exact htf, hhk.trans hh⟩
  rw [hgb]
  exact hnl b (hl ▸ hb) hb0

/-- **A block an allocation handed out**, of `n > 0` bytes: the function holds it besides;
`TABLES`' buffers as they were. -/
theorem RtB.alloc (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {nb : List HeapBlock} {σ1 σ2 : RtState} {d1 d2 : MachineData} (h : RtB rt σ0 m0 nb σ1 d1)
    (hk0 : Kept m0.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hpost : RtPost rt Sc σ1 σ2 (fun _ ↦ False) d1 d2) {p : BitVec 64} {n : Nat}
    (hH : Handed Sc σ1 σ2 (fun _ ↦ False) d1 d2 p n) (hn : 0 < n)
    (hl : σ2.live = (p, n) :: σ1.live) (hh : HoleKept d1 d2) :
    RtB rt σ0 m0 (nb ++ [(p, n)]) σ2 d2 ∧ gPowBlocks d2.dmem = gPowBlocks d1.dmem := by
  obtain ⟨hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := h
  have hown : ∀ a, σ2.own a → Fresh σ0 m0 a := fun a ho => by
    rcases hpost.2.2.2.2.1 a ho with h | h | h
    · exact hrt.2.2 a h
    · exact .inr (unm_of hk0 h)
    · exact h.elim
  have hsub : ∀ b ∈ σ1.live, b ∈ σ2.live := fun b hb => by rw [hl]; exact List.mem_cons_of_mem _ hb
  obtain ⟨hrt2, htab2, hgb⟩ := rt_after hpre hS hrt htab hnf hk0 hrsp hpost hown
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fun b hb => hsub b (gPowBlocks_live htab hb))
  have hfr : ∀ i < n, Fresh σ0 m0 (p + BitVec.ofNat 64 i) := fun i hi => by
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hrt.2.2 _ h
    · exact .inr (unm_of hk0 h)
    · exact h.elim
  -- the new block is none of the live ones before
  have hnew : ∀ b ∈ σ1.live, b ≠ (p, n) := fun b hb he => by
    have hap : σ2.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := hrt2.2.1.1.2.1
    rw [hl, List.pairwise_cons] at hap
    have := hap.1 b hb
    subst he
    simp only [Apart] at this
    omega
  refine ⟨⟨hrt2, htab2, fun b hb => hsub b (hkl b hb), fun b hb hb0 => ?_, ⟨?_, fun b hb => ?_⟩,
    fun b hb hb0 i hi => ?_, fun b hb => ?_, by unfold TabFrom; rw [hgb]; exact htf, hhk.trans hh⟩,
    hgb⟩
  · rw [hl] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl (List.mem_append_right _ (List.mem_singleton_self _))
    · rcases hnl b hb hb0 with h | h
      · exact .inl (List.mem_append_left _ h)
      · exact .inr (hgb ▸ h)
  · refine List.nodup_append.mpr ⟨how.1, List.nodup_singleton _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact hnew a (how.2 a ha).2.1
  · rcases List.mem_append.mp hb with hb | hb
    · exact ⟨(how.2 b hb).1, hsub _ (how.2 b hb).2.1, (how.2 b hb).2.2⟩
    · rw [List.mem_singleton] at hb
      subst hb
      refine ⟨hn, by rw [hl]; exact List.mem_cons_self, fun i hi => ?_⟩
      rcases hfr i hi with h | h
      · exact .inl h
      · exact .inr h
  · rw [hl] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hfr i hi
    · exact hnf b hb hb0 i hi
  · rw [hgb]
    rcases List.mem_append.mp hb with hb | hb
    · exact hnt b hb
    · rw [List.mem_singleton] at hb
      subst hb
      exact fun ht => hnew _ (gPowBlocks_live htab ht) rfl

/-- **A block the function holds, freed**: it holds the others. -/
theorem RtB.free (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {nb : List HeapBlock} {blk : HeapBlock} {σ1 σ2 : RtState} {d1 d2 : MachineData}
    (h : RtB rt σ0 m0 (nb ++ [blk]) σ1 d1)
    (hk0 : Kept m0.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hpost : RtPost rt Sc σ1 σ2 (InRange blk.1 blk.2) d1 d2)
    (hl : σ2.live = σ1.live.erase blk) (hh : HoleKept d1 d2) :
    RtB rt σ0 m0 nb σ2 d2 := by
  obtain ⟨hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := h
  have hbl : blk ∈ σ1.live := (how.2 blk (List.mem_append_right _ (List.mem_singleton_self _))).2.1
  have hbt : ∀ t ∈ gPowBlocks d1.dmem, Apart t.1 t.2 blk.1 blk.2 := fun t ht =>
    pairwise_apart hrt.2.1.1.2.1 (gPowBlocks_live htab ht) hbl fun he =>
      hnt blk (List.mem_append_right _ (List.mem_singleton_self _)) (he ▸ ht)
  obtain ⟨hbn, hbnw, -, -, hbpos, -⟩ := hrt.2.1.1.2.2 blk hbl
  have hbfr : ∀ i < blk.2, Fresh σ0 m0 (blk.1 + BitVec.ofNat 64 i) := fun i hi =>
    (how.2 blk (List.mem_append_right _ (List.mem_singleton_self _))).2.2 i hi
  have hGfr : ∀ a, InRange blk.1 blk.2 a → Fresh σ0 m0 a := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := inRange_cases hbnw ha
    exact hbfr i hi
  have hown : ∀ a, σ2.own a → Fresh σ0 m0 a := fun a ho => by
    rcases hpost.2.2.2.2.1 a ho with h | h | h
    · exact hrt.2.2 a h
    · exact .inr (unm_of hk0 h)
    · exact hGfr a h
  have hnd := live_nodup hrt.2.1.1
  have hne : ∀ b ∈ σ1.live, b ≠ blk → b ∈ σ2.live := fun b hb hne => by
    rw [hl]; exact (List.mem_erase_of_ne hne).mpr hb
  have hsub : ∀ b ∈ σ2.live, b ∈ σ1.live ∧ b ≠ blk := fun b hb => by
    rw [hl] at hb
    exact ⟨List.mem_of_mem_erase hb, fun he => by
      subst he; exact (List.Nodup.not_mem_erase hnd) hb⟩
  -- `TABLES`' buffers are not the block
  have htne : ∀ t ∈ gPowBlocks d1.dmem, t ≠ blk := fun t ht he => by
    have := hbt t ht
    rw [he] at this
    unfold Apart at this
    omega
  obtain ⟨hrt2, htab2, hgb⟩ := rt_after hpre hS hrt htab hnf hk0 hrsp hpost hown
    (fun i hi h => Fresh.not_mine (hGfr _ h) (tables_safe hpre hi).1)
    (fun t ht i hi h => by
      have htl := gPowBlocks_live htab ht
      obtain ⟨-, htnw, -⟩ := hrt.2.1.1.2.2 t htl
      exact not_inRange_of_apart htnw hbnw (hbt t ht) hi h)
    (fun t ht => hne t (gPowBlocks_live htab ht) (htne t ht))
  -- the block is none of the entry's
  have h0 : blk ∉ σ0.live := fun h0 => by
    have hm := (pre_rt hpre).2.2.1.2.2 blk h0
    rcases hbfr 0 hbpos with h | h
    · exact (pre_rt hpre).2.2.1.1 blk h0 0 hbpos h
    · have := hm.1 0 hbpos
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hnbd : nb.Nodup := (List.nodup_append.mp how.1).1
  have hnb : blk ∉ nb := fun h => (List.nodup_append.mp how.1).2.2 blk h blk
    (List.mem_singleton_self _) rfl
  refine ⟨hrt2, htab2, fun b hb => hne b (hkl b hb) fun he => h0 (he ▸ hb), fun b hb hb0 => ?_,
    ⟨hnbd, fun b hb => ?_⟩, fun b hb hb0 => hnf b (hsub b hb).1 hb0,
    fun b hb => by rw [hgb]; exact hnt b (List.mem_append_left _ hb),
    by unfold TabFrom; rw [hgb]; exact htf, hhk.trans hh⟩
  · obtain ⟨hb1, hbne⟩ := hsub b hb
    rcases hnl b hb1 hb0 with h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl h
      · exact absurd (List.mem_singleton.mp h) hbne
    · exact .inr (hgb ▸ h)
  · obtain ⟨hpos, hlv, hfr⟩ := how.2 b (List.mem_append_left _ hb)
    exact ⟨hpos, hne b hlv fun he => hnb (he ▸ hb), hfr⟩

/-! ## Writes to the stack and to the function's blocks -/

/-- **`RtB` across writes** to the stack or to blocks `ws` the function holds, none of `TABLES`'
buffers. -/
theorem RtB.write (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {nb ws : List HeapBlock}
    {σ : RtState} {d d' : MachineData} (h : RtB rt σ0 m0 nb σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ a, R a → scratchRet m0 S a ∨ ∃ b ∈ ws, InRange b.1 b.2 a)
    (hws : ∀ b ∈ ws, b ∈ nb) :
    RtB rt σ0 m0 nb σ d' := by
  obtain ⟨hrt, htab, hkl, hnl, how, hnf, hnt, htf, hhk⟩ := h
  have hwl : ∀ b ∈ ws, b ∈ σ.live := fun b hb => (how.2 b (hws b hb)).2.1
  have hwt : ∀ b ∈ ws, ∀ t ∈ gPowBlocks d.dmem, Apart t.1 t.2 b.1 b.2 := fun b hb t ht =>
    pairwise_apart hrt.2.1.1.2.1 (gPowBlocks_live htab ht) (hwl b hb) fun he =>
      hnt b (hws b hb) (he ▸ ht)
  -- a written byte of a block: its offset, the block's facts
  have hblk : ∀ b ∈ ws, ∀ a, InRange b.1 b.2 a → ∃ i < b.2, a = b.1 + BitVec.ofNat 64 i :=
    fun b hb a ha => inRange_cases (hrt.2.1.1.2.2 b (hwl b hb)).2.1 ha
  have hnm : ∀ a, R a → Mine σ0 S m0 a → False := fun a hr hm => by
    rcases hR a hr with h | ⟨b, hb, ha⟩
    · exact hm.2.2 h
    · obtain ⟨i, hi, rfl⟩ := hblk b hb a ha
      exact Fresh.not_mine ((how.2 b (hws b hb)).2.2 i hi) hm
  have hno : ∀ a, R a → ¬σ.own a := fun a hr ho => by
    rcases hR a hr with h | ⟨b, hb, ha⟩
    · exact Fresh.not_stack hpre (hrt.2.2 a ho) h
    · obtain ⟨i, hi, rfl⟩ := hblk b hb a ha
      exact hrt.2.1.1.1 b (hwl b hb) i hi ho
  have ht56 : ∀ i < 56, d'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi =>
    hs _ fun hr => hnm _ hr (tables_safe hpre hi).1
  have hbuf : ∀ t ∈ gPowBlocks d.dmem, ∀ i < t.2,
      d'.dmem.get? (t.1 + BitVec.ofNat 64 i) = d.dmem.get? (t.1 + BitVec.ofNat 64 i) :=
    fun t ht i hi => hs _ fun hr => by
      have htl := gPowBlocks_live htab ht
      rcases hR _ hr with h | ⟨b, hb, ha⟩
      · exact live_off_stack hpre hnf htl hi h
      · exact not_inRange_of_apart (hrt.2.1.1.2.2 t htl).2.1 (hrt.2.1.1.2.2 b (hwl b hb)).2.1
          (hwt b hb t ht) hi ha
  have hhk' : HoleKept m0 d' := hhk.write hs fun a hr => by
    rcases hR a hr with h | ⟨b, hb, ha⟩
    · exact .inl (stack_ok hpre h).1
    · obtain ⟨i, hi, rfl⟩ := hblk b hb a ha
      exact .inr ((hrt.2.1.1.2.2 b (hwl b hb)).1 i hi)
  refine ⟨hrt.frame hs hk hno fun l hl i hi hr => hnm _ hr (got_mine hpre hl hi),
    gPowTablesAt_frame htab hk ht56 hbuf, hkl, fun b hb hb0 => ?_, how, hnf,
    fun b hb => by rw [gPowBlocks_frame ht56]; exact hnt b hb,
    by unfold TabFrom; rw [gPowBlocks_frame ht56]; exact htf, hhk'⟩
  rw [gPowBlocks_frame ht56]
  exact hnl b hb hb0

/-! ## The cuts' regions and a runtime call -/

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **A byte of a `mk` cut's first eleven regions** was not handed out and is none of a callee's
stack (its RSP `fsz` below the entry's). -/
theorem base_byte (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : BaseOk c = true)
    {d1 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {r : Nat} (hr : r < 11)
    {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬Fresh σ0 m0 (b + BitVec.ofNat 64 i) ∧ ¬scratch d1 Sc (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases base_cases hpre hA hc hr hb with ⟨-, rfl, rfl⟩ | hm
  · have hx : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - fsz + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    obtain ⟨hm, ho, -⟩ := frame_ok hpre (by omega) (a := rspOf m0 - BitVec.ofNat 64 fsz +
      BitVec.ofNat 64 i) (by rw [hx]; omega) (by rw [hx]; omega)
    refine ⟨fun h => h.elim ho fun h => ?_, fun h => ?_⟩
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
    · have h1 : (rspOf d1).toNat = (rspOf m0).toNat - fsz := by
        rw [hrsp, toNat_sub_ofNat (by omega)]
      unfold scratch at h
      rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at h
      omega
  · exact ⟨fun h => Fresh.not_mine h (hm i hi), fun h => (hm i hi).2.2 (scratch_m0 hpre hS hrsp h)⟩

/-- **A runtime call from a `mk` cut of the base regions alone** (RSP `fsz` below the entry's),
giving the runtime handed-out bytes `G`, is a `CallEff`. -/
theorem rt_callEff (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : BaseOk c = true)
    (hlen : c.rs.length = 11) {Sy : SState} {d1 d2 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    {σ1 σ2 : RtState} {G : BitVec 64 → Prop} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ1 d1)
    (hpost : RtPost rt Sc σ1 σ2 G d1 d2) (hG : ∀ a, G a → Fresh σ0 m0 a) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff (c.envAt k g st.data) (Out σ0 S m0) m0 B g' p clim
      (fun a => σ1.own a ∨ scratch d1 Sc a ∨ G a ∨ (d1.dmem.get? a).isNone) d1 d2 :=
  CallEff.of_rtpost hpost (hA.kept.trans (hm.kept_ro hA.wf)) (fun a h => Fresh.out (hrt.2.2 a h))
    (fun a h => .inl (scratch_out hpre hS hrsp h)) (fun a h => Fresh.out (hG a h))
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi h => by
      have hr11 : r < 11 := hlen ▸ regions_lt (B := c.toCut) hr
      obtain ⟨hf, hs⟩ := base_byte hpre hS hA hc hrsp hr11 hr hi
      rcases h with h | h | h
      · exact hf (hrt.2.2 _ h)
      · exact hs h
      · exact hf (hG _ h))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
