module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Run
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Next
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `next`'s call, composed

The placed write calls the adapter's `next` (`Callee.ShuntNextSpec`) at two sites, its iterator at
`it(%rsp)` (`1968`, `1680`). `next_call`: from the run (`PRun`) at `m`, a walk's leaf that spilled
frame bytes and called `next` (RDI `it(%rsp)`, the iterator's fields and the words they point to in
memory), the machine reaches `next`'s return with the run holding the same blocks and the loop's
state but the runtime's (`cont`): `Some` cell `base + j` (`start` one more), or the range done; or
the residual the error of `OutOfMemory` with its blocks handed out (`err`); or a stop. The frame's
bytes but `start` and the residual are kept, and the held blocks' bytes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (slot_notLim)
open ProverX64V3Clmul.Execute.SegWalk (u32Arg NewErrAt errBytes)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat} {s0 s : LS} {m0 m : MachineData} {eb : List Region}

/-- A frame range of region `0` that `frameFree` passes: its bytes are spills. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.slot_spill (h : On c s L m) {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hff : frameFree false [] [(0, o + 8, o + 8 + n)] = true) {p : BitVec 64}
    (hp : InRange (c.slot o) n p) :
    InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p ∧
      ¬ (slotBytes c p ∨ iterBytes c p) := by
  have hnw := h.frame_noWrap
  have hr := slot_range hnw hle hn hp
  have hl : limW (c.env m [] [] 0) [(0, o + 8, o + 8 + n)] p :=
    ⟨_, List.mem_singleton_self _, c.R - 8#64, frameBytes, rfl, by dsimp only; omega,
      by dsimp only; omega⟩
  obtain ⟨⟨-, hnr, hns⟩, hnl⟩ := h.spills_ok (ex := []) (ret := 0) hff p hl
  refine ⟨?_, hnr, hns, fun h' ↦ hnl (h'.elim .inl fun h' ↦ .inr (.inl h'))⟩
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- **`next`'s call and return** (see the module's docstring). -/
theorem next_call (C : Callee.ShuntNextSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h0 : On c s0 L m0) (h : PRun c s0 L m0 eb s m)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo)
    {S : SState} {st1 : MachineState} (hm1 : Match (c.env m ex ro ret) S st1.data) {i : Nat}
    (hcall : Stop.Ok (c.env m ex ro ret) k st1 (.call Callee.shuntNextLabel i))
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hok : frameFree false ro lim = true)
    (hl0 : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameBytes)
    (hl0' : lim.all (fun q ↦ q.1 == 0) = true)
    (hmiss : [(20, 4), (72, 8), (1232, 8), (1264, 8)].all (fun on ↦ lim.all fun q ↦
      decide (q.2.2 ≤ on.1 + 8) || decide (on.1 + 8 + on.2 ≤ q.2.1)) = true)
    {it : Nat} (hit : it + 40 ≤ frameBytes) (hit2 : 1272 ≤ it) (h1484 : it + 32 ≤ 1484 ∨ 1488 ≤ it)
    (hffW : frameFree false [] [(0, it + 16 + 8, it + 16 + 8 + 4)] = true)
    (hrdi : reg st1.data .rdi = c.slot it) {pc base j n : Nat}
    (hw0 : WordAt st1.data.dmem (c.slot it) 8 (c.slot 72).toNat)
    (hw8 : WordAt st1.data.dmem (c.slot (it + 8)) 8 (c.slot 1484).toNat)
    (hwj : WordAt st1.data.dmem (c.slot (it + 16)) 4 j)
    (hwn : WordAt st1.data.dmem (c.slot (it + 20)) 4 n)
    (hw24 : WordAt st1.data.dmem (c.slot (it + 24)) 8 (c.slot 464).toNat)
    (hprog : WordAt st1.data.dmem (c.slot 72) 8 c.ph.program.toNat)
    (hpc : WordAt st1.data.dmem (c.slot 80) 4 pc)
    (hbase : WordAt st1.data.dmem (c.slot 1484) 4 base)
    (hres : WordAt st1.data.dmem (c.slot 464) 8 (2 ^ 64 - 1)) {R : MachineState → Prop}
    (cont : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + i) →
      PRun c s0 L m0 eb s' st'.data →
      s'.mem = s.mem ∧ s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk →
      (∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (c.slot (it + 16)) 4 p →
        ¬ InRange (c.slot 464) errBytes p → st'.data.dmem.get? p = st1.data.dmem.get? p) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) →
      (∀ b ∈ eb, ∀ p, InRange b.1 b.2 p → st'.data.dmem.get? p = m.dmem.get? p) →
      ((j < n ∧ base + j < 2 ^ 28 ∧ u32Arg st'.data .rax = 1 ∧ u32Arg st'.data .rdx = base + j ∧
          WordAt st'.data.dmem (c.slot (it + 16)) 4 (j + 1) ∧
          WordAt st'.data.dmem (c.slot 464) 8 (2 ^ 64 - 1)) ∨
        (n ≤ j ∧ u32Arg st'.data .rax = 0 ∧ WordAt st'.data.dmem (c.slot (it + 16)) 4 j ∧
          WordAt st'.data.dmem (c.slot 464) 8 (2 ^ 64 - 1))) →
      Eventually (step1 Host.exe) R st')
    (err : ∀ (st' : MachineState) (s' : LS) (ee : List Region) (f : Nat → Option UInt8),
      st'.pc = Host.addrOf (k + i) → On c s' L st'.data → Step c s0 s' (eb ++ ee) m0 st'.data →
      KeepsSlots c m0 st'.data → (∀ b ∈ eb, TempSafe c s' st'.data b) →
      (∀ b ∈ ee, b ∉ s'.blocks) → (∀ b ∈ eb, b ∉ ee) →
      s'.mem = s.mem ∧ s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk →
      (∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (c.slot (it + 16)) 4 p →
        ¬ InRange (c.slot 464) errBytes p → st'.data.dmem.get? p = st1.data.dmem.get? p) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) →
      (∀ b ∈ eb, ∀ p, InRange b.1 b.2 p → st'.data.dmem.get? p = m.dmem.get? p) →
      j < n → 2 ^ 28 ≤ base + j → u32Arg st'.data .rax = 0 →
      NewErrAt st'.data.dmem (c.slot 464) f pc ee →
      WordAt st'.data.dmem (c.slot 464 + 24#64) 4 6 → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', AtStop st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st1 := by
  have hon := h.on
  have hnw := hon.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  obtain ⟨hsl, hce⟩ := hon.spillLeaf_of_match hwf hm1 hrsp hw hok hl0 (hm1.df.trans hon.df)
  obtain ⟨hk1, W0, hs0, hW0⟩ := hsl
  have hW0' : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p := fun p hp ↦
    ⟨.inl (hW0 p hp).1, (hW0 p hp).2.1, fun h' ↦ (hW0 p hp).2.2 (.inl h')⟩
  have hpre := hon.shuntNextPre hce.1 hce.2 hk1 hs0 (fun p hp ↦ ⟨(hW0' p hp).1, (hW0' p hp).2.1⟩)
    hit (by omega) h1484 (by omega) hrdi hw0 hw8 hwj hwn hw24 hprog hpc hbase hres
  -- The leaf kept the run's words.
  have hsW : SameOutside m.dmem st1.data.dmem (limW (c.env m ex ro ret) lim) :=
    hm1.sameOutside_within hwf hw
  have keepL : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st1.data.dmem (c.slot o) n v := fun hle hn hmi hwd ↦
    wordAt_keep hwd fun p hp ↦ hsW p (slot_notLim hb0 hnw hl0' hle hn hmi hp)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmiss
  obtain ⟨m20, m72, m1232, m1264⟩ := hmiss
  refine call_leafS hcall (C s.σ (c.slot 72) (c.slot 1484) (c.slot 464) c.ph.program pc base j n)
    hpre (fun st' hpc' hrsp' hpost ↦ ?_) hstop
  obtain ⟨hdf', σ', ee, hrp, hno, hswap, hhand, hcase⟩ := hpost
  have hrsp'' : rspOf st'.data = c.R := by rw [hrsp', hce.1]; exact BitVec.sub_add_cancel _ _
  have hr16 : reg st1.data .rdi + 16#64 = c.slot (it + 16) := by
    rw [hrdi]; exact E5.Pre.slot_off c it 16
  -- The call's writes: `start` and the residual, frame spills.
  have hout : ∀ p, (InRange (reg st1.data .rdi + 16#64) 4 p ∨ InRange (c.slot 464) errBytes p) →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := by
    rintro p (hp | hp)
    · rw [hr16] at hp
      obtain ⟨h1, h2, h3, -⟩ := hon.slot_spill (o := it + 16) (n := 4) (by omega) (by decide)
        hffW hp
      exact ⟨h1, h2, h3⟩
    · obtain ⟨h1, h2, h3, -⟩ := hon.slot_spill (o := 464) (n := errBytes) (by decide) (by decide)
        (by decide) hp
      exact ⟨h1, h2, h3⟩
  have hpos : ∀ b ∈ ee, 0 < b.2 := by
    rcases hcase with ⟨-, rfl, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, -, -, f, hne, -⟩
    · simp
    · simp
    · exact NewErrAt.pos hne
  obtain ⟨σ'', tb', hon', hstep', hfresh, hkeep⟩ := hon.of_frameCallW hce.1 hce.2 hk1 hs0 hW0' hout
    hrp hdf' (fun p hp ↦ hno p (hp.elim (fun hp ↦ ⟨_, List.mem_cons_self, hp⟩)
      fun hp ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hp⟩)) hswap hhand hpos
    hrsp'' hbaby
  -- What the call kept: the frame off its writes, the callee-saved registers, the held blocks.
  have hfr : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (c.slot (it + 16)) 4 p →
      ¬ InRange (c.slot 464) errBytes p → st'.data.dmem.get? p = st1.data.dmem.get? p :=
    fun p hp h1 h2 ↦ hkeep p hp fun h' ↦ h'.elim (fun h' ↦ h1 (by rwa [hr16] at h')) h2
  have hsv : ∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r := fun r hr ↦
    hrp.1.1 r hr
  have hTs : ∀ b ∈ eb, TempSafe c { s with σ := σ'', tb := tb' } st'.data b ∧
      ∀ p, InRange b.1 b.2 p → st'.data.dmem.get? p = m.dmem.get? p := fun b hb ↦
    TempSafe.of_step hon' hstep' (h.temp b hb)
  have kw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → o + n ≤ it + 16 →
      o + n ≤ 464 ∨ 464 + 104 ≤ o →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v := fun hle hn h1 h2 hmi hwd ↦
    wordAt_keep (keepL hle hn hmi hwd) fun p hp ↦ by
      have hr := slot_range hnw hle hn hp
      refine hfr p ?_ (fun h' ↦ ?_) fun h' ↦ ?_
      · unfold NoWrap at hnw
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]; omega
      · have := slot_range hnw (o := it + 16) (n := 4) (by omega) (by decide) h'; omega
      · have := slot_range hnw (o := 464) (n := errBytes) (by decide) (by decide) h'
        have : errBytes = 104 := rfl
        omega
  have hsame : ({ s with σ := σ'', tb := tb' } : LS).mem = s.mem ∧
      ({ s with σ := σ'', tb := tb' } : LS).r = s.r ∧ ({ s with σ := σ'', tb := tb' } : LS).ks = s.ks ∧
      ({ s with σ := σ'', tb := tb' } : LS).es = s.es ∧ ({ s with σ := σ'', tb := tb' } : LS).rh = s.rh ∧
      ({ s with σ := σ'', tb := tb' } : LS).hk = s.hk := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hkS : KeepsSlots c m st'.data := fun p hp ↦ by
    have hF : InRange (c.R - 8#64) frameBytes p := by
      obtain ⟨r, hr, h1, h2⟩ := slot_ranges hnw hp
      have := slotRanges_le r hr
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']; omega
    rw [hkeep p hF fun h' ↦ (hout p h').2.2 hp]
    exact hs0 p fun h' ↦ (hW0 p h').2.2 (.inl hp)
  rcases hcase with ⟨hle, rfl, hax, hwj', hres'⟩ | ⟨hlt, hb28, rfl, hax, hdx, hwj', hres'⟩ |
    ⟨hlt, hge, hax, hwj', f, hne, htag⟩
  · refine cont st' _ hpc' (h.next h0 hon' (by simpa using hstep') hkS
      (kw (o := 20) (n := 4) (by decide) (by decide) (by omega) (by decide) m20 h.pc)
      (kw (o := 72) (n := 8) (by decide) (by decide) (by omega) (by decide) m72 h.program)
      (kw (o := 1232) (n := 8) (by decide) (by decide) (by omega) (by decide) m1232 h.steps)
      (kw (o := 1264) (n := 8) (by decide) (by decide) (by omega) (by decide) m1264 h.count)) hsame hfr hsv
      (fun b hb ↦ (hTs b hb).2) (.inr ⟨hle, hax, by rwa [hr16] at hwj', hres'⟩)
  · refine cont st' _ hpc' (h.next h0 hon' (by simpa using hstep') hkS
      (kw (o := 20) (n := 4) (by decide) (by decide) (by omega) (by decide) m20 h.pc)
      (kw (o := 72) (n := 8) (by decide) (by decide) (by omega) (by decide) m72 h.program)
      (kw (o := 1232) (n := 8) (by decide) (by decide) (by omega) (by decide) m1232 h.steps)
      (kw (o := 1264) (n := 8) (by decide) (by decide) (by omega) (by decide) m1264 h.count)) hsame hfr hsv
      (fun b hb ↦ (hTs b hb).2) (.inl ⟨hlt, hb28, hax, hdx, by rwa [hr16] at hwj', hres'⟩)
  · have hst := Step.trans_eb h0 hon h.step hstep' fun b hb ↦
      ⟨TempSafe.not_block (h.temp b hb), (h.temp b hb).1⟩
    refine err st' _ ee f hpc' hon' hst (fun p hp ↦ (hkS p hp).trans (h.keeps p hp))
      (fun b hb ↦ (hTs b hb).1) hfresh (fun b hb hbe ↦ ?_) hsame hfr hsv (fun b hb ↦ (hTs b hb).2)
      hlt hge hax hne htag
    -- A held block's first byte was mapped and not the runtime's at the call: no handed block.
    have hT := h.temp b hb
    have h0b := Hints.inRange_off0 (b := b.1) (i := 0) hT.1
    rw [show b.1 + BitVec.ofNat 64 0 = b.1 by simp] at h0b
    obtain ⟨hmap, hno0, -⟩ := hT.2 b.1 h0b
    rcases ((hhand b hbe).2.2 0 hT.1).1 with ho | hu | hf
    · rw [show b.1 + BitVec.ofNat 64 0 = b.1 by simp] at ho
      exact hno0 ho
    · rw [show b.1 + BitVec.ofNat 64 0 = b.1 by simp] at hu
      exact not_isNone_of_isSome (hk1 _ hmap) hu
    · exact hf

end

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
