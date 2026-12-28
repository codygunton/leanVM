module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Model
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# The encode loop's facts

`Core r pc j`: what `PArm` says, but the encoded prefix (which `encode_isSome` gives): instruction
`pc` of tag `j`, the loop's ghosts, the runtime (`RtIn`, the function holding the stacked buffer)
and the stacked words before it. The inner cuts add the arm's offsets (`Opnds`), the tuple's words
known so far (`Tup`) and `TABLES` built (`Built`).

Across a leaf that writes the frame and the stacked buffer only, `Core` carries over
(`RtIn.frame2`, `wordsAt_frame`, `built_frame`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Shim (encode gPowWord)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## The facts -/

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **Instruction `pc`, of tag `j`**: the loop's ghosts (`32` `pc`, `34` the bytes left, `35` its
address, `EncG`), the runtime holding the stacked buffer, `TABLES` built past the first
instruction, the stacked words before it. -/
def Core (pc j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ h : pc < r.prog.length, opTag r.prog[pc] = j ∧
    g 32 = BitVec.ofNat 64 pc ∧ g 34 = BitVec.ofNat 64 (48 * (r.prog.length - pc)) ∧
    g 35 = g 33 + BitVec.ofNat 64 (48 * pc) ∧ EncG r g ∧
    RtIn (0 < pc) rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d ∧
    WordsAt d.dmem (g 31).toNat (stackedUpTo r.prog.length pc (tuplesOf (r.prog.take pc))).toList

/-- The arm's offsets (`opnds`, `u32`s) in ghosts `100` on. -/
def Opnds (pc : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ op, r.prog[pc]? = some op → ∀ s (h : s < (opnds op).length),
    (opnds op)[s] < 2 ^ 32 ∧ g (100 + s) = BitVec.ofNat 64 ((opnds op)[s])

/-- The tuple's words `known` in ghosts `80` on. -/
def Tup (pc : Nat) (known : List Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ op, r.prog[pc]? = some op → ∀ i ∈ known, g (80 + i) = BitVec.ofNat 64 ((tupOf op).getD i 0)

/-- `TABLES` built: its `Once` word `0`. -/
def Built (d : MachineData) : Prop := WordAt d.dmem (addrOf gPowTablesLabel + 48#64) 4 0

/-- **At an inner cut** of the arm of instruction `pc`: `Core`, the offsets, the tuple's words
`known`, `TABLES` built if `b`. -/
def F (pc j : Nat) (known : List Nat) (b : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Core rt r pc j g d ∧ Opnds r pc g ∧ Tup r pc known g ∧ (b → Built d)

end

theorem parm_iff [Kraken.Labels] {rt : Runtime} {r : Run} {pc j : Nat} {g : Nat → BitVec 64}
    {d : MachineData} : PArm rt r pc j g d ↔ Core rt r pc j g d := by
  constructor
  · rintro ⟨h, ht, -, h32, h34, h35, hg, hrt, hw⟩
    exact ⟨h, ht, h32, h34, h35, hg, hrt, hw⟩
  · rintro ⟨h, ht, h32, h34, h35, hg, hrt, hw⟩
    exact ⟨h, ht, fun op _ ↦ encode_isSome op, h32, h34, h35, hg, hrt, hw⟩

/-- **`Core` with other ghosts and memory**: the loop's ghosts (`30` to `55`) kept, the runtime and
the stacked words at the new state. -/
theorem core_ghosts [Kraken.Labels] {rt : Runtime} {r : Run} {pc j : Nat} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : Core rt r pc j g d) (hg : ∀ q, 30 ≤ q → q < 56 → g' q = g q)
    (hrt : RtIn (0 < pc) rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d')
    (hws : WordsAt d'.dmem (g 31).toNat
      (stackedUpTo r.prog.length pc (tuplesOf (r.prog.take pc))).toList) :
    Core rt r pc j g' d' := by
  obtain ⟨hpc, ht, h32, h34, h35, ⟨hn0, hn1, hal, h30, h33, h36, hmul, h48⟩, -, -⟩ := h
  refine ⟨hpc, ht, (hg 32 (by omega) (by omega)).trans h32, (hg 34 (by omega) (by omega)).trans h34,
    by rw [hg 35 (by omega) (by omega), hg 33 (by omega) (by omega)]; exact h35,
    ⟨hn0, hn1, by rw [hg 31 (by omega) (by omega)]; exact hal, (hg 30 (by omega) (by omega)).trans h30, (hg 33 (by omega) (by omega)).trans h33,
      (hg 36 (by omega) (by omega)).trans h36,
      fun i hi h8 => (hg (40 + i) (by omega) (by simp [encMult] at hi; omega)).trans (hmul i hi h8),
      by rw [hg 48 (by omega) (by omega), hg 31 (by omega) (by omega)]; exact h48⟩,
    by rw [hg 31 (by omega) (by omega)]; exact hrt, by rw [hg 31 (by omega) (by omega)]; exact hws⟩

/-! ## The runtime across writes to the frame and to the function's blocks -/

/-- Two distinct live blocks share no byte. -/
theorem live_byte_ne {σ : RtState} {d : DataMem} (hl : LiveApart σ d) {b b' : HeapBlock}
    (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b' ≠ b) {i j : Nat} (hi : i < b.2) (hj : j < b'.2) :
    b'.1 + BitVec.ofNat 64 j ≠ b.1 + BitVec.ofNat 64 i := by
  have : Std.Symm (fun b b' : HeapBlock ↦ Apart b.1 b.2 b'.1 b'.2) :=
    ⟨fun _ _ h ↦ by unfold Apart at h ⊢; omega⟩
  have hap : Apart b'.1 b'.2 b.1 b.2 := hl.2.1.forall hb' hb hne
  have hnw := (hl.2.2 b hb).2.1
  have hnw' := (hl.2.2 b' hb').2.1
  unfold NoWrap at hnw hnw'
  unfold Apart at hap
  intro he
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega


section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- A byte of the frame: from `fsz` below the entry's RSP to its return address. -/
def FrameB (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - fsz ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8

/-- A byte of one of the blocks `nb`. -/
def InNb (nb : List HeapBlock) (a : BitVec 64) : Prop := ∃ b ∈ nb, ∃ i < b.2, a = b.1 + BitVec.ofNat 64 i

/-- **`RtIn` across writes** to the frame and to the function's blocks `nb`, none of them one of
`TABLES`' buffers. -/
theorem RtIn.frame2 (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {nb : List HeapBlock} {d d' : MachineData} (h : RtIn Tb rt σ0 m0 nb d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → FrameB m0 a ∨ InNb nb a) : RtIn Tb rt σ0 m0 nb d' := by
  obtain ⟨hdf0, σ, hrt, htab, hkl, hnl, how, hnf, hnb, htf, hhk⟩ := h
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : ∀ {a}, FrameB m0 a → (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a :=
    fun ha => frame_ok hpre hS ha.1 ha.2
  have hfs : ∀ {a}, FrameB m0 a → scratchRet m0 S a := fun ha => frame_stack hpre hS ha.1 ha.2
  -- a byte of a block of `nb`: live now, the runtime's or not data memory at the entry
  have hnbl : ∀ {a}, InNb nb a → ∃ b ∈ σ.live, ∃ i < b.2, a = b.1 + BitVec.ofNat 64 i ∧
      (σ0.own a ∨ Unm m0 a) ∧ b ∈ nb := fun ⟨b, hb, i, hi, ha⟩ => by
    obtain ⟨-, hall⟩ := how
    obtain ⟨-, hlive, hprov⟩ := hall b hb
    exact ⟨b, hlive, i, hi, ha, ha ▸ hprov i hi, hb⟩
  have hR' : ∀ a, R a → ¬σ.own a := fun a ha ho => by
    rcases hR a ha with hf | hn
    · obtain ⟨hm, hno, -⟩ := hfr hf
      rcases hrt.2.2 a ho with h | h
      · exact hno h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
    · obtain ⟨b, hb, i, hi, rfl, -⟩ := hnbl hn
      exact hrt.2.1.1.1 b hb i hi ho
  have hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬R (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ha => by
    rcases hR _ ha with hf | hn
    · exact (got_mine hpre hl hi).2.2 (hfs hf)
    · obtain ⟨b, hb, j, hj, he, -⟩ := hnbl hn
      refine hrt.got.2.1 b hb l hl i hi ?_
      rw [he]
      have hnw := (hrt.2.1.1.2.2 b hb).2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega
  have hmine_not : ∀ {a}, Mine σ0 S m0 a → ¬R a := fun {a} hm ha => by
    rcases hR a ha with hf | hn
    · exact hm.2.2 (hfs hf)
    · obtain ⟨-, -, -, -, -, hprov, -⟩ := hnbl hn
      exact hprov.elim hm.2.1 hm.not_unm
  have ht : ∀ i < 56, d'.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi =>
    hs _ (hmine_not (tables_safe hpre hi).1)
  have hb : ∀ b ∈ gPowBlocks d.dmem, ∀ i < b.2,
      d'.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi => hs _ fun ha => by
      have hlive : b ∈ σ.live := gPowBlocks_live htab hb
      by_cases hf : FrameB m0 (b.1 + BitVec.ofNat 64 i)
      · exact live_off_stack hpre hnf hlive hi (hfs hf)
      · obtain ⟨b', hb', j, hj, he, -, hbn⟩ := hnbl ((hR _ ha).resolve_left hf)
        by_cases hbb : b' = b
        · subst hbb; exact hnb b' hbn hb
        · exact live_byte_ne hrt.2.1.1 hlive (how.2 b' hbn).2.1 hbb hi hj he.symm
  have hhk' : HoleKept m0 d' := hhk.write hs fun a ha => by
    rcases hR a ha with hf | hn
    · exact .inl (hfr hf).1
    · obtain ⟨b, hb, i, hi, rfl, -⟩ := hnbl hn
      exact .inr ((hrt.2.1.1.2.2 b hb).1 i hi)
  refine ⟨hdf.trans hdf0, σ, hrt.frame hs hk hR' hg, ?_, hkl, ?_, how, hnf, ?_, ?_, hhk'⟩
  · exact gPowTablesAt_frame htab ht hb
  · intro b hb' hb0
    rcases hnl b hb' hb0 with h | h
    · exact .inl h
    · exact .inr (by rw [gPowBlocks_frame ht]; exact h)
  · rw [gPowBlocks_frame ht]
    exact hnb
  · rw [TabFrom, gPowBlocks_frame ht]
    exact htf

/-- A byte of one of `nb`'s blocks is no frame byte. -/
theorem nb_not_frame (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    {nb : List HeapBlock} {σ : RtState} (how : Owned σ0 m0 σ nb) {a : BitVec 64}
    (h : InNb nb a) : ¬FrameB m0 a := fun hf => by
  obtain ⟨b, hb, i, hi, rfl⟩ := h
  obtain ⟨hm, hno, -⟩ := frame_ok hpre hS hf.1 hf.2
  rcases (how.2 b hb).2.2 i hi with h | h
  · exact hno h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

omit [Host] in
/-- The stacked words across writes that keep the stacked buffer's bytes. -/
theorem wordsAt_keep {d d' : DataMem} {p : BitVec 64} {ws : List Nat} {N : Nat}
    (h : WordsAt d p.toNat ws) (hl : 8 * ws.length ≤ N)
    (he : ∀ i < N, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    WordsAt d' p.toNat ws := fun j hj => by
  have hb : ∀ i < 8, d'.get? (elemAddr p.toNat 8 j + BitVec.ofNat 64 i) =
      d.get? (elemAddr p.toNat 8 j + BitVec.ofNat 64 i) := fun i hi => by
    simp only [elemAddr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [Repr.addr_add]
    exact he _ (by omega)
  obtain ⟨hm, hw⟩ := h j hj
  refine ⟨fun i hi => by rw [hb i hi]; exact hm i hi, ?_⟩
  rw [← hw]
  exact ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq fun i hi => by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hb i hi

end

/-! ## A leaf that writes the frame only -/

/-- The ranges of `lim` are in the frame (region `0`, `fsz + 8` bytes). -/
def FrOnly (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ fsz + 8)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}
  {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g0 : Nat → BitVec 64}
  {st st' : MachineState}

/-- **A byte of a range of `lim` in the frame** is a frame byte. -/
theorem inLim_frame (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc0 : c.rs[0]? = some (17, fsz + 8))
    {lim : List (Nat × Nat × Nat)} (hl : FrOnly lim = true) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) lim a) : FrameB m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  simp only [FrOnly, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨h0, hhi⟩ := hl q hq
  rw [h0, Cut.regions_get, hc0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
  exact ⟨by omega, by omega⟩

/-- **`Core` across a leaf that writes the frame only**, its ghosts `30` to `55` those of `g`
(the cut's, or others `Core` holds with). -/
theorem core_leaf {r : Run} (hpre : ProgramNewPre rt S r.σ0 r.cbs r.prog r.hints r.cbl r.m0)
    (hS : fsz ≤ S) (hA : At2 k r.m0 fsz (Out r.σ0 S r.m0) (Hp r.σ0 r.m0) c P g0 st (rtRel r.σ0.own))
    (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} (hm : Match (c.envAt k g0 st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true)
    {pc j : Nat} (hcore : Core rt r pc j g st.data) {g' : Nat → BitVec 64}
    (hg : ∀ i, 30 ≤ i → i < 56 → g' i = g i) : Core rt r pc j g' st'.data := by
  obtain ⟨hpc, ht, h32, h34, h35, ⟨hn0, hn1, hal, h30, h33, h36, hmul, h48⟩, hrt, hws⟩ := hcore
  have hs : SameOutside st.data.dmem st'.data.dmem (InLim (c.envAt k g0 st.data) lim) :=
    hm.sameOutside_within hA.wf hw
  have hR : ∀ a, InLim (c.envAt k g0 st.data) lim a → FrameB r.m0 a := fun a ha =>
    inLim_frame hpre hS hA hc0 hl ha
  have hrt' := RtIn.frame2 hpre hS hrt hs
    (hm.kept_ro hA.wf) hm.df fun a ha => .inl (hR a ha)
  have hown := hrt.2.choose_spec.2.2.2.2.1
  refine ⟨hpc, ht, (hg 32 (by omega) (by omega)).trans h32, (hg 34 (by omega) (by omega)).trans h34,
    by rw [hg 35 (by omega) (by omega), hg 33 (by omega) (by omega)]; exact h35,
    ⟨hn0, hn1, by rw [hg 31 (by omega) (by omega)]; exact hal,
      (hg 30 (by omega) (by omega)).trans h30, (hg 33 (by omega) (by omega)).trans h33,
      (hg 36 (by omega) (by omega)).trans h36,
      fun i hi h8 => (hg (40 + i) (by omega) (by simp [encMult] at hi; omega)).trans (hmul i hi h8),
      by rw [hg 48 (by omega) (by omega), hg 31 (by omega) (by omega)]; exact h48⟩,
    by rw [hg 31 (by omega) (by omega)]; exact hrt', ?_⟩
  rw [hg 31 (by omega) (by omega)]
  refine wordsAt_keep hws (N := 128 * r.prog.length) ?_ fun i hi => hs _ fun ha => ?_
  · rw [Array.length_toList, size_stackedUpTo]; omega
  · exact nb_not_frame hpre hS hown ⟨_, List.mem_singleton_self _, i, hi, rfl⟩ (hR _ ha)

/-- **`TABLES` built, across a leaf that writes the frame only.** -/
theorem built_leaf (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc0 : c.rs[0]? = some (17, fsz + 8))
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true)
    (h : WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0) :
    WordAt st'.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 :=
  tables_wordAt (o := 48) (fun i hi => (hm.sameOutside_within hA.wf hw) _ fun ha =>
    (tables_safe hpre hi).1.2.2 (frame_stack hpre hS (inLim_frame hpre hS hA hc0 hl ha).1
      (inLim_frame hpre hS hA hc0 hl ha).2)) (by omega) h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
