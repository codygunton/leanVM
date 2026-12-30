module

public import ProverX64V3Clmul.Shim.StartK.Exit

/-!
# `start`'s walk: `free` and words a leaf writes

- `Gives`, `give_live`: a call that gives back blocks `start` owns (`free`'s, `gives_free`; a drop
  glue's): the runtime with the rest, `LiveFrom` still, the other blocks' bytes kept;
- `give_call`: a leaf at such a call reaches the cut after it with `SBase` for the rest;
- `word_bytes`, `word_low32`: a word whose bytes a leaf wrote.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk Rt Ctx inRange_exists inRange_of live_apart)

@[expose] public section

/-! ## Words and conditions -/

/-- A test of a ghost against `0`. -/
theorem eval_eq0 [Kraken.Labels] (env : Env) (j : Nat) :
    (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = (env.vars j == 0#64) := by
  show (low .W64 (env.vars j) == low .W64 (BitVec.ofNat 64 0)) = _
  simp [low]

/-- A ghost a leaf's condition finds `0`. -/
theorem ghost_eq0 [Kraken.Labels] {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = true) : env.vars j = 0#64 := by
  rw [eval_eq0] at h
  simpa using h

/-- A ghost a leaf's condition finds not `0`. -/
theorem ghost_ne0 [Kraken.Labels] {env : Env} {j : Nat}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval env = false) : env.vars j ≠ 0#64 := by
  rw [eval_eq0] at h
  simpa using h

/-- A word whose eight bytes are a value's. -/
theorem word_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : wordOf d a 8 = x.toNat :=
  (LibcWitness.wordAt_of_byteOf (d := d) (a := a) (x := x) fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi).2

/-- A word whose low four bytes are a value's, modulo `2 ^ 32`. -/
theorem word_low32 {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) :
    wordOf d a 8 % 2 ^ 32 = x.toNat % 2 ^ 32 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, h0, h1, h2, h3, Option.getD_some]
  have b4 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 4)).getD 0)
  have b5 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 5)).getD 0)
  have b6 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 6)).getD 0)
  have b7 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 7)).getD 0)
  simp only [byteOf, UInt8.toNat_ofNat']
  omega

section
variable [Host] {c : SC}

/-! ## The stack, the frame and the statics -/

/-- The callees' stack at a call (RSP the frame's base) is the entry's stack. -/
theorem scratchRet_stack (h : SHyp c) {d : MachineData} (hrsp : rspOf d = c.base) {p : BitVec 64}
    (hp : scratchRet d c.S p) : scratchRet c.m0 (c.S + fsz) p := by
  rw [← stack_scratch h]
  unfold scratchRet at hp
  rw [hrsp] at hp
  exact inRange_mono hp (by omega)

/-- A byte of the callees' stack at a call is not fresh. -/
theorem scratchRet_not_fresh (h : SHyp c) {d : MachineData} (hrsp : rspOf d = c.base)
    {p : BitVec 64} (hp : scratchRet d c.S p) : ¬ c.rc.Fresh p :=
  stack_not_fresh h ((stack_scratch h).mpr (scratchRet_stack h hrsp hp))

/-- A frame byte past the return address's slot is not in a call leaf's write `(0, 0, 8)`. -/
theorem frame_not_ret (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {i : Nat} (hi8 : 8 ≤ i)
    (hi : i < fsz + 8) : ¬ InLim (A.env g d ret) [(0, 0, 8)] (c.base + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [List.mem_singleton] at hq
  subst hq
  have hA0 : A.rs[0]? = some (17, fsz + 8) := rs_get hrs (by decide)
  rw [base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have := h.rsp
  have hbt := SC.base_toNat h
  simp only at h1 h2
  rw [toNat_add_ofNat _ _ (by omega)] at h2
  omega

/-- A frame byte is in none of a leaf's frame writes that miss it. -/
theorem frame_not_in (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    {i : Nat} (hi : i < fsz + 8) (hl : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ i ∨ i < q.2.1)) :
    ¬ InLim (A.env g d ret) lim (c.base + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, hqi⟩ := hl q hq
  have hA0 : A.rs[0]? = some (17, fsz + 8) := rs_get hrs (by decide)
  rw [hq0, base0 hA0 hfx, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have := h.rsp
  have hbt := SC.base_toNat h
  have ha : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := toNat_add_ofNat _ _ (by omega)
  simp only [ha] at h1 h2
  omega

/-- A fresh byte is in none of a leaf's writes (`limOk`). -/
theorem fresh_not_lim (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) {a : BitVec 64} (hf : c.rc.Fresh a) :
    ¬ InLim (A.env g d ret) lim a := fun hl ↦ by
  rcases lim_cases h hrs hfx hlim hl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact (held_frame h ht).not_fresh hf
  · exact (held_res h ht).not_fresh hf
  · exact (held_outp h (by omega)).not_fresh hf

/-- The frame's bytes are apart from the GOT slots. -/
theorem gotApart_frame (h : SHyp c) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ fsz + 8) :
    GotApart (c.base + BitVec.ofNat 64 o) n := by
  intro l hl i hi hin
  have := h.rsp
  have hb := SC.base_toNat h
  obtain ⟨j, hj, he⟩ := inRange_exists (show NoWrap (c.base + BitVec.ofNat 64 o) n by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hin
  rw [ProverAsm.Model.End.Repr.addr_add] at he
  exact (writable_frame h (show o + j < fsz + 8 by omega)).2.1 l hl i hi he.symm

/-- A byte of the output's words `16` to `32` is the output's. -/
theorem outp_words (h : SHyp c) {a : BitVec 64} (ha : InRange (at' c.outp 16) 16 a) :
    InRange c.outp 32 a := by
  obtain ⟨-, hnw, -⟩ := h.objs (c.outp, 32) (by simp [SC.outp])
  have hnw' : c.outp.toNat + 32 ≤ 2 ^ 64 := hnw
  unfold at' at ha
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
  rw [inRange_iff (show NoWrap c.outp 32 from hnw')]
  omega

/-- **A read-only region's bytes** (`startRo`, apart from the statics memory) at a cut past phase
A: as at the entry, where they were data memory. -/
theorem static_kept (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {r : BitVec 64 × Nat} (hro : r ∈ startRo) {i : Nat} (hi : i < r.2)
    (hm : (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    s.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  have hr : r ∈ staticRegions := by simp [staticRegions, hro]
  obtain ⟨-, -, hreg, hown⟩ := h.statics
  obtain ⟨-, -, hx⟩ := hreg r (List.mem_append_left _ hr)
  obtain ⟨hstk, hobj⟩ := hx i hi
  have hs : ¬ scratchRet c.m0 (c.S + fsz) (r.1 + BitVec.ofNat 64 i) := hstk
  refine hA.frame _ fun hx' ↦ ?_
  rcases hx' with hd | hH | hO | hU
  · rw [hdirty] at hd
    rcases dirty0_final h hrs hA.fixed hd with hs' | hw | hw
    · exact hs (inRange_mono hs' (by omega))
    · exact hobj (c.res, 296) List.mem_cons_self hw
    · rcases hw with hw | hw
      · exact hobj (c.outp, 32) (List.mem_cons_of_mem _ List.mem_cons_self) (outp_words h hw)
      · exact (h.sm _ hw).2.2.2.2.2.2 r hro (inRange_ofs _ hi)
  · exact hH
  · rcases hO with hO | hO | hO
    · exact (hown r (List.mem_append_left _ hr)).2 i hi hO
    · exact hs ((stack_scratch h).mp (below_stack h hO))
    · exact (h.sm _ hO).2.2.2.2.2.2 r hro (inRange_ofs _ hi)
  · unfold Unm at hU
    rw [Option.isNone_iff_eq_none.mp hU] at hm
    cases hm

/-- A static region's byte is in none of a leaf's writes (`limOk`). -/
theorem static_not_lim (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (hlim : limOk A lim = true) {r : BitVec 64 × Nat} (hr : r ∈ staticRegions) {i : Nat}
    (hi : i < r.2) : ¬ InLim (A.env g d ret) lim (r.1 + BitVec.ofNat 64 i) := fun hl ↦ by
  obtain ⟨-, -, hreg, -⟩ := h.statics
  obtain ⟨-, -, hx⟩ := hreg r (List.mem_append_left _ hr)
  obtain ⟨hstk, hobj⟩ := hx i hi
  have := h.rsp
  have hbt := SC.base_toNat h
  rcases lim_cases h hrs hfx hlim hl with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · refine hstk ?_
    show scratchRet c.m0 (c.S + fsz) _
    rw [← stack_scratch h, he, inRange_iff (by rw [low_toNat h]; omega), low_toNat h,
      toNat_add_ofNat _ _ (by omega), hbt]
    omega
  · obtain ⟨-, hnw, -⟩ := h.objs (c.res, 296) (by simp [SC.res])
    exact hobj (c.res, 296) List.mem_cons_self (he ▸ inRange_of hnw ht)
  · obtain ⟨-, hnw, -⟩ := h.objs (c.outp, 32) (by simp [SC.outp])
    exact hobj (c.outp, 32) (List.mem_cons_of_mem _ List.mem_cons_self)
      (he ▸ inRange_of hnw (show 16 + t < 32 by omega))

/-- A frame byte past the return address's slot is not on a call's stack (RSP the frame's base). -/
theorem frame_not_scratch (h : SHyp c) {d : MachineData} (hrsp : rspOf d = c.base) {i : Nat}
    (hi8 : 8 ≤ i) (hi : i < fsz + 8) : ¬ scratchRet d c.S (c.base + BitVec.ofNat 64 i) := by
  have := h.rsp
  have hb := SC.base_toNat h
  unfold scratchRet
  rw [hrsp, inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
    BitVec.toNat_ofNat, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte is on the entry's stack. -/
theorem frame_scratch0 (h : SHyp c) {i : Nat} (hi : i < fsz + 8) :
    scratchRet c.m0 (c.S + fsz) (c.base + BitVec.ofNat 64 i) := by
  have := h.rsp
  have hb := SC.base_toNat h
  have hl := low_toNat h
  rw [← stack_scratch h, inRange_iff (by omega), hl, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A static region's bytes**: off the entry's stack, none of the runtime's at the entry, the
region not wrapping around and apart from the GOT slots. -/
theorem static_facts (h : SHyp c) {r : BitVec 64 × Nat} (hr : r ∈ staticRegions) :
    NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ i < r.2,
      ¬ scratchRet c.m0 (c.S + fsz) (r.1 + BitVec.ofNat 64 i) ∧ ¬ c.σ₀.own (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hreg, hown⟩ := h.statics
  obtain ⟨hnw, hgot, hx⟩ := hreg r (List.mem_append_left _ hr)
  exact ⟨hnw, hgot, fun i hi ↦ ⟨(hx i hi).1, (hown r (List.mem_append_left _ hr)).2 i hi⟩⟩

omit [Host] in
/-- `HintsJtAt` in memory that agrees with it on the table's bytes. -/
theorem hintsJtAt_congr' [Kraken.Labels] {d d' : DataMem} (h : HintsJtAt d)
    (hag : ∀ i < 64, d'.get? ((Kraken.label! hintsJtLabel).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! hintsJtLabel).toBitVec + BitVec.ofNat 64 i)) : HintsJtAt d' := by
  obtain ⟨hm, hnw, hj⟩ := h
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact hm i hi, hnw, fun j hjl ↦ ?_⟩
  obtain ⟨v, hb, hv⟩ := hj j hjl
  refine ⟨v, fun i hi ↦ ?_, hv⟩
  simp only [List.length_map, List.length_range] at hi
  rw [ProverAsm.Model.End.Repr.addr_add, hag _ (by omega), ← ProverAsm.Model.End.Repr.addr_add]
  exact hb i (by simpa using hi)

theorem hintsJt_ro [Kraken.Labels] : ((Kraken.label! hintsJtLabel).toBitVec, 64) ∈ startRo := by
  simp [startRo]

theorem hintsJt_mem [Kraken.Labels] :
    ((Kraken.label! hintsJtLabel).toBitVec, 64) ∈ staticRegions := by
  simp [staticRegions, startRo]

/-- **The hint map drop's jump table** at a cut past phase A, and after a leaf of it. -/
theorem hintsJt_at (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {lim : List (Nat × Nat × Nat)} (hlim : limOk A lim = true)
    {d : DataMem} (hsame : ∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → d.get? a = s.data.dmem.get? a) :
    HintsJtAt d := by
  have h0 : HintsJtAt c.m0.dmem := h.statics.1.2.2.2.1
  exact hintsJtAt_congr' h0 fun i hi ↦ by
    rw [hsame _ (static_not_lim h hrs hA.fixed hlim hintsJt_mem hi)]
    exact static_kept h hrs hdirty hA hintsJt_ro hi (h0.1 i hi)

/-- A block of fresh bytes is not one the runtime had live at the entry. -/
theorem fresh_not_live0 (h : SHyp c) {b : HeapBlock} (hf : ProverX64V3Clmul.Shim.FreshB c.rc b)
    (hpos : 0 < b.2) : b ∉ c.σ₀.live := fun hl ↦ by
  have hla := h.rtpre.2.2.1
  have hm := (hla.2.2 b hl).1 0 hpos
  rcases hf 0 hpos with ho | hu
  · exact hla.1 b hl 0 hpos ho
  · have hu' : (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 0)).isNone = true := hu
    rw [Option.isNone_iff_eq_none.mp hu'] at hm
    cases hm

/-- `RtPost` for more writes. -/
theorem rtPost_mono {rt : Runtime} {S : Nat} {σ σ' : RtState} {W W' : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' W m m') (hW : ∀ a, W a → W' a) :
    RtPost rt S σ σ' W' m m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4.mono fun a ha ↦ ?_, fun p hp ↦ ?_, h6⟩
  · rcases ha with ha | ha | ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl (hW a ha)))
    · exact .inr (.inr (.inr ha))
  · rcases h5 p hp with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (hW p hx))

theorem mem_of_mem_eraseAll {b : HeapBlock} :
    ∀ {ds l : List HeapBlock}, b ∈ ProverX64V3Clmul.KeccakGkr.eraseAll ds l → b ∈ l
  | [], _, h => h
  | _ :: ds, _, h => List.mem_of_mem_erase (mem_of_mem_eraseAll (ds := ds) h)

/-- A block that was given back is live no more: the live blocks are pairwise different. -/
theorem not_mem_eraseAll {b : HeapBlock} : ∀ {ds l : List HeapBlock}, l.Nodup → b ∈ ds → b ∉ ProverX64V3Clmul.KeccakGkr.eraseAll ds l
  | d :: ds, l, hn, hb, h => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hn.not_mem_erase (mem_of_mem_eraseAll (ds := ds) h)
    · exact not_mem_eraseAll (ds := ds) (hn.erase d) hb h

/-- **A call that gives the blocks `G` back** to the runtime, from `σ` to `σ'`: its `RtPostFree`
of them, the live blocks those of `σ` but `G`. -/
def Gives (c : SC) (σ σ' : RtState) (G : List HeapBlock) (m m' : MachineData) : Prop :=
  RtPostFree c.rt c.S σ σ' (ProverX64V3Clmul.KeccakGkr.InBlocks G) m m' ∧
    (∀ b ∈ σ'.live, b ∈ σ.live) ∧ (∀ b ∈ σ.live, b ∉ G → b ∈ σ'.live) ∧ ∀ b ∈ G, b ∉ σ'.live

/-- **The runtime after a call that gives back blocks `G` of `todo`**: the blocks `todo'`, of
`todo` but `G`, still owned, `LiveFrom`; the other blocks' bytes kept. -/
theorem give_live (h : SHyp c) {σ σ' : RtState} {todo todo' G : List HeapBlock}
    {m m' : MachineData} (hn : RtNow c.rc σ m.dmem) (ht : TodoOk c.rc σ todo m.dmem m.dmem)
    {L : RtState → Prop} (hlf : L σ)
    (hL : L σ → (∀ b ∈ σ'.live, b ∈ σ.live) → (∀ b ∈ σ.live, b ∉ G → b ∈ σ'.live) →
      (∀ b ∈ G, b ∉ c.σ₀.live) → L σ') (hk : KeptRel (rtRel c.σ₀.own) c.m0.dmem m.dmem)
    (hscr : ∀ a, scratch m c.S a → ¬ c.rc.Fresh a) (hG : ∀ b ∈ G, b ∈ todo)
    (hpost : Gives c σ σ' G m m') (hnd : todo'.Nodup) (hsub : ∀ b ∈ todo', b ∈ todo ∧ b ∉ G) :
    (RtNow c.rc σ' m'.dmem ∧ TodoOk c.rc σ' todo' m'.dmem m'.dmem ∧ L σ') ∧
    ∀ b ∈ todo, b ∉ G → ∀ i < b.2,
      m'.dmem.get? (b.1 + BitVec.ofNat 64 i) = m.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, hinv, hla, hso, hown, hgot, -⟩, hl1, hl2, -⟩ := hpost
  have hkeep : ∀ b ∈ todo, b ∉ G → ∀ i < b.2,
      m'.dmem.get? (b.1 + BitVec.ofNat 64 i) = m.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro b hb hbG i hi
    obtain ⟨hl', hf', -, -⟩ := ht.2 b hb
    refine hso _ fun hx ↦ ?_
    rcases hx with hx | hx | ⟨g, hg, hx⟩ | hx
    · exact hn.2.1.1 b hl' i hi hx
    · exact hscr _ hx (hf' i hi)
    · have hne : b ≠ g := fun he ↦ hbG (he ▸ hg)
      obtain ⟨hlg, -⟩ := ht.2 g (hG g hg)
      obtain ⟨j, hj, he⟩ := inRange_exists (hn.2.1.2.2 g hlg).2.1 hx
      exact live_apart hn.2.1 hl' hlg hne hi hj he
    · have := (hn.2.1.2.2 b hl').1 i hi
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
  refine ⟨⟨⟨hinv, hla, hgot, fun a ha ↦ ?_⟩, ⟨hnd, fun b hb ↦ ?_⟩, ?_⟩, hkeep⟩
  · rcases hown a ha with hx | hx | ⟨g, hg, hx⟩
    · exact hn.2.2.2 a hx
    · exact hk.isNoneRt hx
    · obtain ⟨hlg, hfg, -⟩ := ht.2 g (hG g hg)
      obtain ⟨j, hj, rfl⟩ := inRange_exists (hn.2.1.2.2 g hlg).2.1 hx
      exact hfg j hj
  · obtain ⟨hbt, hbG⟩ := hsub b hb
    obtain ⟨hl', hf', -, hpos'⟩ := ht.2 b hbt
    exact ⟨hl2 b hl' hbG, hf', fun _ _ ↦ rfl, hpos'⟩
  · refine hL hlf hl1 hl2 fun b0 hg hb0 ↦ ?_
    obtain ⟨-, hfg, -, hposg⟩ := ht.2 b0 (hG b0 hg)
    exact fresh_not_live0 h hfg hposg hb0

/-- **The live set from the entry's** after a call that gives back blocks `G`, none live at the
entry: the others are those of `T` that were not given back. -/
theorem LiveFrom.gives {σ σ' : RtState} {G T T' : List HeapBlock} (hlf : LiveFrom c T σ)
    (hl1 : ∀ b ∈ σ'.live, b ∈ σ.live) (hl2 : ∀ b ∈ σ.live, b ∉ G → b ∈ σ'.live)
    (hG : ∀ b ∈ G, b ∉ c.σ₀.live) (hl3 : ∀ b ∈ G, b ∉ σ'.live) (hT : ∀ b ∈ T, b ∈ G ∨ b ∈ T') : LiveFrom c T' σ' :=
  ⟨fun b0 hb0 ↦ hl2 b0 (hlf.1 b0 hb0) fun hg ↦ hG b0 hg hb0, fun b' hb' ↦ (hlf.2 b' (hl1 b' hb')).imp_right
    (And.imp_right fun h ↦ (hT b' h).resolve_left fun hg ↦ hl3 b' hg hb')⟩

/-- `free`'s return as a call that gives its block back. -/
theorem gives_free {σ : RtState} {b : HeapBlock} {m m' : MachineData}
    (hrdi : reg m .rdi = b.1) (hne : b.1 ≠ 0) (hnd : σ.live.Nodup)
    (hpost : FreePost c.rt c.S σ b.2 m m') : ∃ σ', Gives c σ σ' [b] m m' := by
  obtain ⟨σ', h0 | ⟨-, hrp, hlive⟩, -⟩ := hpost
  · exact absurd (hrdi ▸ h0.1) hne
  rw [hrdi] at hrp hlive
  refine ⟨σ', RtPostFree.mono_rt hrp fun a ha ↦ ⟨b, List.mem_singleton_self _, ha⟩,
    fun b' hb' ↦ ?_, fun b' hb' hn ↦ ?_, fun b' hb' ↦ ?_⟩
  · rw [hlive] at hb'
    exact List.mem_of_mem_erase hb'
  · rw [hlive]
    exact (List.mem_erase_of_ne fun he ↦ hn (List.mem_singleton.mpr he)).mpr hb'
  · obtain rfl := List.mem_singleton.mp hb'
    rw [hlive]
    exact hnd.not_mem_erase

/-- **A call that gives back blocks `G` of `todo`**, the runtime's states `L` at the leaf's cut and `L'` after the call (which
may speak of the memory; the call keeps the statics and the fresh live blocks but `G`), from a leaf of `A` (writing `lim`, `limOk`)
to the cut `B` after it under `sg`, the callee's contract `Spec (label! l) Pc Qc`: given `Pc` from
the leaf's facts and a `Gives` from `Qc`, `P'` from `SBase` for `todo'` and the other blocks'
bytes. -/
theorem give_callL (h : SHyp c) {A B : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlab : A.labels = labsIdx) (hA6 : A.rs.length = 6)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {todo todo' G : List HeapBlock} {rs : List (BitVec 64 × Nat)}
    {L : RtState → Prop} (L' : DataMem → RtState → Prop) (hb0 : SBaseOn c rs L todo s.data) {S : SState}
    {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {i : Nat} {l : Label}
    (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call l i)) (hi : B.i = i)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {sg : List (Nat × Sym)}
    (hok : callOk2 sg [] [] A B 6 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered sg (exOf [] []) A B) = true)
    (hBlen : B.rs.length ≤ 6)
    (hal : ∀ d, ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d) =
      (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ d, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d)).toNat < q.2)
    (hG : ∀ b ∈ G, b ∈ todo) (hnd : todo'.Nodup) (hsub : ∀ b ∈ todo', b ∈ todo ∧ b ∉ G)
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pc σ) (Qc σ))
    (hPc : ∀ σ, RtNow c.rc σ s1.data.dmem → TodoOk c.rc σ todo s1.data.dmem s1.data.dmem →
      RtPre c.rt c.S σ s1.data → s1.data.df = false → KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem →
      rspOf s1.data = c.base →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) →
      Pc σ s1.data ∧ ∀ m', Qc σ s1.data m' →
        m'.df = false ∧ HoleKept s1.data m' ∧ ∃ σ', Gives c σ σ' G s1.data m')
    (hP : ∀ s2 : MachineState, SBaseOn c rs (L' s2.data.dmem) todo' s2.data →
      (∀ b ∈ todo, b ∉ G → ∀ j < b.2,
        s2.data.dmem.get? (b.1 + BitVec.ofNat 64 j) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 j)) →
      (∀ a, c.Held a → ¬ InLim (A.envAt c.k g s.data) lim a →
        s2.data.dmem.get? a = s.data.dmem.get? a) →
      P' (gOf sg (A.envAt c.k g s.data)) s2.data)
    (hrsS : ∀ r ∈ rs, r ∈ staticsIn c.m0.dmem)
    (hL : ∀ (σ σ' : RtState) (d' : DataMem), L σ → (∀ b ∈ σ'.live, b ∈ σ.live) →
      (∀ b ∈ σ.live, b ∉ G → b ∈ σ'.live) → (∀ b ∈ G, b ∉ c.σ₀.live) → (∀ b ∈ G, b ∉ σ'.live) → RtNow c.rc σ' d' →
      (∀ r ∈ staticsIn c.m0.dmem, ∀ i < r.2,
        d'.get? (r.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (r.1 + BitVec.ofNat 64 i)) →
      (∀ b ∈ σ.live, b ∉ G → ProverX64V3Clmul.Shim.FreshB c.rc b → ∀ i < b.2,
        d'.get? (b.1 + BitVec.ofNat 64 i) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 i)) → L' d' σ') :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c B P' (gOf sg (A.envAt c.k g s.data)) s2) s1 := by
  obtain ⟨hb1, hk1, hsame⟩ := leaf_base h h.got hrs hA hm hw hlim hb0 hrsS
  obtain ⟨hdf1, ⟨σ, hn1, ht1, hlf1, hth⟩, hR1, hH1, hag1⟩ := hb1
  have hA0 : A.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 6 by decide), hrs]; rfl
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm hrsp
  obtain ⟨hPc1, hQ⟩ := hPc σ hn1 ht1 (rtpre_of h hn1 hk1 hrsp1) hdf1 hk1 hrsp1 hsame
  have hfreshG : ∀ a, ProverX64V3Clmul.KeccakGkr.InBlocks G a → c.rc.Fresh a := fun a ⟨b, hb, hin⟩ ↦ by
    obtain ⟨hl, hf, -⟩ := ht1.2 b (hG b hb)
    obtain ⟨j, hj, rfl⟩ := inRange_exists (hn1.2.1.2.2 b hl).2.1 hin
    exact hf j hj
  have hgC : ∀ d, gC sg [] [] (A.envAt c.k g s.data) d = gOf sg (A.envAt c.k g s.data) :=
    fun _ ↦ rfl
  refine Eventually.mono (At2.call hA hm hpc (hspec σ) hPc1 hi (σ := sg) (res := [])
    (resM := []) (p := 6) (lim := lim) (clim := []) (cp := [])
    (Rc := Rc c σ (ProverX64V3Clmul.KeccakGkr.InBlocks G) s1.data) hok ?_) fun s2 h' ↦ h'
  intro s2 hq
  obtain ⟨hdf2, hH2, σ', hgv⟩ := hQ s2.data hq
  have hrp := hgv.1
  have hscr : ∀ a, scratch s1.data c.S a → ¬ c.rc.Fresh a := fun a hs ↦ by
    unfold scratch at hs
    rw [hrsp1] at hs
    exact below_not_fresh h hs
  obtain ⟨hrt2, hkeep⟩ := give_live h hn1 ht1 (L := fun _ ↦ True) trivial (fun _ _ _ _ ↦ trivial) hk1 hscr hG hgv hnd hsub
  have hlf2 : L' s2.data.dmem σ' := by
    refine hL σ σ' s2.data.dmem hlf1 hgv.2.1 hgv.2.2.1 (fun b hb hb0 ↦ ?_) hgv.2.2.2 hrt2.1 (fun r hr i hi ↦ ?_)
      fun b hb hbG hf i hi ↦ ?_
    · obtain ⟨-, hf, -, hpos⟩ := ht1.2 b (hG b hb)
      exact fresh_not_live0 h hf hpos hb0
    · obtain ⟨hm0, hf, hs, -, -⟩ := static_byte h hr hi
      rw [← hsame _ fun hl ↦ (writable_lim h h.got hrs hA.fixed hlim hl).2.2.2.1 ⟨r, hr, i, hi, rfl⟩]
      refine hrp.2.2.2.1 _ fun hx ↦ ?_
      rcases hx with hx | hx | hx | hx
      · exact hf (hn1.2.2.2 _ hx)
      · unfold scratch at hx
        rw [hrsp1] at hx
        exact hs ((stack_scratch h).mp (below_stack h hx))
      · exact hf (hfreshG _ hx)
      · have := hk1.getRt (fun ho ↦ hf (.inl ho)) hm0
        rw [Option.isNone_iff_eq_none.mp hx] at this
        cases this
    · rw [← hsame _ fun hl ↦ (writable_lim h h.got hrs hA.fixed hlim hl).1.not_fresh (hf i hi)]
      refine hrp.2.2.2.1 _ fun hx ↦ ?_
      rcases hx with hx | hx | ⟨b', hb', hx⟩ | hx
      · exact hn1.2.1.1 b hb i hi hx
      · exact hscr _ hx (hf i hi)
      · have hlb' := (ht1.2 b' (hG b' hb')).1
        obtain ⟨j, hj, he⟩ := inRange_exists (hn1.2.1.2.2 b' hlb').2.1 hx
        exact live_apart hn1.2.1 hb hlb' (fun he ↦ hbG (he ▸ hb')) hi hj he
      · have := (hn1.2.1.2.2 b hb).1 i hi
        rw [Option.isNone_iff_eq_none.mp hx] at this
        cases this
  refine ⟨callEff_give h hrs hlab hA hrp hn1.2.2.2 hk1 hrsp1 (fun a h' ↦ .inr h') (fun a h' ↦ .inl (hfreshG a h'))
      (fun a h' ↦ ⟨h', hfreshG a h'⟩)
      (fun r _ _ h6 hr ↦ absurd (regions_lt hr) (by rw [hA6]; omega)),
    fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by omega), ?_, ?_,
    fun a h' ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv (h'.elim id False.elim)),
    ?_⟩
  · rw [hgC s2.data]
    exact hal s2.data
  · rw [hgC s2.data]
    exact hbd s2.data
  · rw [hgC s2.data]
    have hso := hrp.2.2.2.1
    refine hP s2 ⟨hdf2, ⟨σ', hrt2.1, hrt2.2.1, hlf2, hrp.threads.1.trans hth.1, hrp.threads.2.trans hth.2⟩, fun p hp hm0 ↦ ?_, hH1.trans hH2,
      agree_post h hn1 hrsp1 hrp (fun a h' ↦ .inr (hfreshG a h')) hag1 hrsS⟩ (fun b' hb' hne j hj ↦ ?_)
      fun a ha hl ↦ ?_
    · rw [← hR1 p hp hm0]
      refine hso p fun hx ↦ ?_
      obtain ⟨ho, hsc, -, -⟩ := h.areas p hp
      rcases hx with hx | hx | hx | hx
      · exact Ctx.not_fresh hm0 ho (hn1.2.2.2 _ hx)
      · unfold scratch at hx
        rw [hrsp1] at hx
        exact hsc ((stack_scratch h).mp (below_stack h hx))
      · exact Ctx.not_fresh hm0 ho (hfreshG _ hx)
      · have := hk1.getRt ho hm0
        rw [Option.isNone_iff_eq_none.mp hx] at this
        cases this
    · rw [hkeep b' hb' hne j hj, hsame _ fun hl ↦ ?_]
      obtain ⟨hl', hf', -⟩ := ht1.2 b' hb'
      rcases lim_cases h hrs hA.fixed hlim hl with ⟨t, ht, he⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
      · exact (held_frame h ht).not_fresh (he ▸ hf' j hj)
      · exact (held_res h ht).not_fresh (he ▸ hf' j hj)
      · exact (held_outp h (by omega)).not_fresh (he ▸ hf' j hj)
    · rw [← hsame a hl]
      refine hso a fun hx ↦ ?_
      rcases hx with hx | hx | hx | hx
      · exact ha.not_fresh (hn1.2.2.2 _ hx)
      · unfold scratch at hx
        rw [hrsp1] at hx
        exact ha.2.2.1 hx
      · exact ha.not_fresh (hfreshG _ hx)
      · have := hk1.getRt ha.2.1 ha.1
        rw [Option.isNone_iff_eq_none.mp hx] at this
        cases this

/-- **A call that gives back blocks `G` of `todo`**, from a leaf of `A` (writing `lim`, `limOk`)
to the cut `B` after it under `sg`, the callee's contract `Spec (label! l) Pc Qc`: given `Pc` from
the leaf's facts and a `Gives` from `Qc`, `P'` from `SBase` for `todo'` and the other blocks'
bytes. -/
theorem give_call (h : SHyp c) {A B : Cut2}
    (hrs : A.rs.take 6 = baseRs) (hlab : A.labels = labsIdx) (hA6 : A.rs.length = 6)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s) {todo todo' G : List HeapBlock} {rs : List (BitVec 64 × Nat)}
    (hb0 : SBaseOn c rs (LiveFrom c todo) todo s.data) {S : SState}
    {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data) {i : Nat} {l : Label}
    (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1 (.call l i)) (hi : B.i = i)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) {sg : List (Nat × Sym)}
    (hok : callOk2 sg [] [] A B 6 S lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (covered sg (exOf [] []) A B) = true)
    (hBlen : B.rs.length ≤ 6)
    (hal : ∀ d, ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d) =
      (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ d, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt c.k (gOf sg (A.envAt c.k g s.data)) d)).toNat < q.2)
    (hG : ∀ b ∈ G, b ∈ todo) (hnd : todo'.Nodup) (hsub : ∀ b ∈ todo', b ∈ todo ∧ b ∉ G)
    {Pc : RtState → MachineData → Prop} {Qc : RtState → MachineData → MachineData → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pc σ) (Qc σ))
    (hPc : ∀ σ, RtNow c.rc σ s1.data.dmem → TodoOk c.rc σ todo s1.data.dmem s1.data.dmem →
      RtPre c.rt c.S σ s1.data → s1.data.df = false → KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem →
      rspOf s1.data = c.base →
      (∀ a, ¬ InLim (A.envAt c.k g s.data) lim a → s1.data.dmem.get? a = s.data.dmem.get? a) →
      Pc σ s1.data ∧ ∀ m', Qc σ s1.data m' →
        m'.df = false ∧ HoleKept s1.data m' ∧ ∃ σ', Gives c σ σ' G s1.data m')
    (hP : ∀ s2 : MachineState, SBaseOn c rs (LiveFrom c todo') todo' s2.data →
      (∀ b ∈ todo, b ∉ G → ∀ j < b.2,
        s2.data.dmem.get? (b.1 + BitVec.ofNat 64 j) = s.data.dmem.get? (b.1 + BitVec.ofNat 64 j)) →
      (∀ a, c.Held a → ¬ InLim (A.envAt c.k g s.data) lim a →
        s2.data.dmem.get? a = s.data.dmem.get? a) →
      P' (gOf sg (A.envAt c.k g s.data)) s2.data)
    (hrsS : ∀ r ∈ rs, r ∈ staticsIn c.m0.dmem := by intro _ hr; exact hr)
    (hall : ∀ b ∈ todo, b ∈ G ∨ b ∈ todo' := by
      intro b hb; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hb ⊢; revert hb; clear * -; tauto) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c B P' (gOf sg (A.envAt c.k g s.data)) s2) s1 :=
  give_callL h hrs hlab hA6 hA (fun _ ↦ LiveFrom c todo') hb0 hm hpc hi hw hlim hrsp hok hcv hBlen hal hbd hG hnd hsub hspec hPc hP hrsS
    fun _ _ _ h1 h2 h3 h4 h5 _ _ _ ↦ h1.gives h2 h3 h4 h5 hall

end

end

end ProverX64V3Clmul.Shim.StartK
