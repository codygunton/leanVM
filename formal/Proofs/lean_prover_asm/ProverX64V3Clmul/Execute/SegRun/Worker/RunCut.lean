module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Kit

/-!
# The segment worker under a run (x86-64): the cuts' regions are the run's

`At2.walkE` asks that each region of a cut is the run's (`Cut.In`):

- `On.cut`: the first fifteen regions of a segment's cut, from its ghosts; the others by `more`;
- `On.cut16`: a cut whose only other region is the page pointers' `Vec`;
- `On.cutB`: a cut whose windows (from region 16 on) lie in blocks of the segment.

`On.block`: a window of the segment's blocks is the run's to read and to write: the block is live, and none of it is frozen. `On.thaw`: no byte that a callee may
write is frozen.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk (Reads Owns Has FrozenIsTable has_live thaw_of)

public section

namespace On

variable {T : Type} [Host] {ρ : RunCfg} {c : Call T}

/-- A frozen byte is the g-power table's or in the done segments' footprint, so it is data memory, none of the runtime's and off the stack. -/
theorem frozen_facts (hρ : On ρ c) (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d) (hk : Kept c.m0.dmem d.dmem) {tb0 tb : Option Hints.GPowHdr} (h0 : Hints.DlogTableAt c.σ c.m0.dmem tb0)
    (hst : Hints.TableStep tb0 tb) (hnew : bl tabIdx = Hints.tableNew tb0 tb) {q : BitVec 64}
    (hq : Hints.TableMem tb q ∨ InRegions (c.K.gBlocks c.m0.dmem c.E.ga c.s.1.g) q) :
    (d.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ scratchRet c.m0 (c.S + workerFrame) q ∧
      (DoneFoot c cc bl q ∨ (c.m0.dmem.get? q).isSome ∧ ¬ c.σ.own q) := by
  rcases hq with hq | hq
  · have hf := TabNow.foot (cc := cc) h0 hst hnew hq
    obtain ⟨h1, h2, h3⟩ := foot_facts he hcc hrt hk hf
    exact ⟨h1, h2, h3, .inl hf⟩
  · obtain ⟨b, hb, hin⟩ := id hq
    obtain ⟨hl, hm, -⟩ := he.gLive b hb
    obtain ⟨i, hi, e⟩ := inRange_addr hin
    have h1 : (c.m0.dmem.get? q).isSome := e ▸ hm i hi
    have h2 : ¬ c.σ.own q := e ▸ he.ok.2.2.1.1 b hl i hi
    exact ⟨hk q h1, fun h ↦ (hrt.own q h).elim h2 fun h ↦ (by
      unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at h1; cases h1), (hρ.gOff q hq).1, .inr ⟨h1, h2⟩⟩

/-- **No byte that a call from the frame's base may write is frozen**, where the call may write `X`, off the done segments' footprint. -/
theorem thaw (hρ : On ρ c) (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {d : MachineData}
    (hrt : c.fr.RtNow σ' (xb ++ doneBlocks bl c.lo cc) d) (hk : Kept c.m0.dmem d.dmem) (ht : TabNow c σ' bl d) (hd : rspOf d = c.fr.base)
    {X : BitVec 64 → Prop} (hX : ∀ q, X q → ¬ DoneFoot c cc bl q ∧ (c.fr.Heapish q ∨ scratchRet c.m0 (c.S + workerFrame) q)) : Thaw ρ σ' c.S d X := by
  obtain ⟨tb0, tb, h0, h1, hst, hnew⟩ := ht
  refine thaw_of hρ.frozen h1 fun q hq hw ↦ ?_
  obtain ⟨hm, ho, hs, hor⟩ := hρ.frozen_facts he hcc hrt hk h0 hst hnew hq
  rcases hw with h | h | h | h
  · exact ho h
  · exact hs (he.ok.scratch_sub hd (scratch_ret h))
  · obtain ⟨h1, h2⟩ := hX q h
    rcases hor with hf | ⟨hm0, ho0⟩
    · exact h1 hf
    · rcases h2 with (h2 | h2) | h2
      · exact ho0 h2
      · unfold Unm at h2; rw [Option.isNone_iff_eq_none.mp h2] at hm0; cases hm0
      · exact hs h2
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

variable [GPowTable T] [SharedGPowTable T]

/-- No byte of the segment's blocks is frozen. -/
theorem unfrozen (hρ : On ρ c) (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {F : Option (Nat → Cell)}
    {d : MachineData} (h : Mid c cc σ' bl xb F d) {b : Region} (hb : b ∈ xb) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ ρ.Frozen d.dmem q := fun hf ↦ by
  obtain ⟨tb0, tb, h0, h1, hst, hnew⟩ := h.table
  obtain ⟨i, hi, rfl⟩ := inRange_addr hq
  obtain ⟨-, -, -, hor⟩ := hρ.frozen_facts he hcc h.rt h.kept h0 hst hnew (hρ.frozen _ _ _ _ h1 (fun _ _ ↦ rfl) _ hf)
  rcases hor with hf | ⟨hm0, ho0⟩
  · exact h.xbFoot b hb i hi hf
  · rcases h.rt.heapish (List.mem_append_left _ hb) i hi with h2 | h2
    · exact ho0 h2
    · unfold Unm at h2; rw [Option.isNone_iff_eq_none.mp h2] at hm0; cases hm0

/-- **A window of the segment's blocks is the run's.** -/
theorem block (hρ : On ρ c) (he : c.Entry) {cc : Nat} (hcc : cc ≤ c.hi) {σ' : RtState} {bl : Nat → List Region} {xb : List Region} {F : Option (Nat → Cell)}
    {d : MachineData} (h : Mid c cc σ' bl xb F d) {b : Region} (hb : b ∈ xb) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ρ.Rd d.dmem q ∧ ρ.Wr d.dmem q :=
  (hρ.ok.live σ' _ (hρ.rt ▸ h.rt.at'.1) h.rt.at'.2.1 q ⟨b, (h.rt.live b).mpr (.inl (List.mem_append_left _ hb)), hq⟩).imp_right fun hw ↦
    hw (hρ.unfrozen he hcc h hb hq)

omit [GPowTable T] [SharedGPowTable T]

/-- A window of a region that the worker reads. -/
theorem rd (hρ : On ρ c) {R : Region} (hR : R ∈ c.reads) {o n : Nat} (hle : o + n ≤ R.2) (d : DataMem) :
    ∀ i < n, ρ.Rd d (R.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
  hρ.reads d _ ⟨R, hR, by rw [addr_add]; exact inRange_of_lt _ (by omega)⟩

/-- **The entry's regions are the run's.** -/
theorem cut7 (hρ : On ρ c) (he : c.Entry) {B : Cut2} {g : Nat → BitVec 64} (hrs : B.rs.take 7 = entryRs) (hb : BaseG c g) (hro : ∀ r < 7, r ≠ 0 → r ∈ B.ro)
    {d : DataMem} (more : ∀ r, 7 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → ∀ i < n, ρ.Rd d (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → ρ.Wr d (b + BitVec.ofNat 64 i))) :
    B.In (ρ.Rd d) (ρ.Wr d) g := by
  intro r b n hbn i hi
  by_cases h7 : 7 ≤ r
  · exact more r h7 b n hbn i hi
  have hbn' : (B.regions g)[r]? = some (b, n) := hbn
  rw [Cut.regions_get, ← List.getElem?_take_of_lt (Nat.lt_of_not_le h7), hrs] at hbn'
  have got : ∀ {l : Label}, l ∈ runtimeSyms → l ≠ "__tls_get_addr" → ∀ j < 8, ρ.Rd d (gotAddr l + BitVec.ofNat 64 j) := fun hl hne j hj ↦
    hρ.ok.got d _ hl hne _ (inRange_at _ hj)
  have ro : r ≠ 0 → r ∉ B.ro → ρ.Wr d (b + BitVec.ofNat 64 i) := fun h2 h3 ↦ absurd (hro r (by omega) h2) h3
  match r, hbn', ro with
  | 0, hbn', _ =>
    cases hbn'
    rw [hb.g17]
    exact (hρ.ok.stk d _ (hρ.frame he (inRange_at _ hi))).imp_right fun h _ ↦ h
  | 1, hbn', ro =>
    cases hbn'
    refine ⟨?_, ro (by decide)⟩
    rw [hb.rdi]
    exact hρ.reads d _ ⟨_, Call.env_mem, inRange_at _ hi⟩
  | 2, hbn', ro => cases hbn'; exact ⟨by rw [hb.g18]; exact got (by decide) (by decide) i hi, ro (by decide)⟩
  | 3, hbn', ro => cases hbn'; exact ⟨by rw [hb.g19]; exact got (by decide) (by decide) i hi, ro (by decide)⟩
  | 4, hbn', ro => cases hbn'; exact ⟨by rw [hb.g20]; exact got (by decide) (by decide) i hi, ro (by decide)⟩
  | 5, hbn', ro => cases hbn'; exact ⟨by rw [hb.g21]; exact got (by decide) (by decide) i hi, ro (by decide)⟩
  | 6, hbn', ro =>
    cases hbn'
    refine ⟨?_, ro (by decide)⟩
    rw [hb.g22]
    exact hρ.reads d _ ⟨_, Call.empty_mem, inRange_at _ hi⟩
  | r + 7, _, _ => exact absurd (Nat.le_add_left 7 r) h7

section
variable {k : Nat} {B : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **The regions of a segment's cut are the run's**: the first fifteen from the ghosts, the others by `more`. -/
theorem cut (hρ : On ρ c) (he : c.Entry) (hA : At2 k c.m0 frameSize c.Out H B P g st) (hrs : B.rs.take 15 = entryRs ++ envRs) (hlab : B.labels = gotLs)
    (hro : ∀ r < 15, r ≠ 0 → r ∈ B.ro) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi)
    (more : ∀ r, 15 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → ∀ i < n,
      ρ.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → ρ.Wr st.data.dmem (b + BitVec.ofNat 64 i))) :
    B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  have h7 : B.rs.take 7 = entryRs := by
    have := congrArg (List.take 7) hrs
    rwa [List.take_take, show min 7 15 = 7 from rfl] at this
  refine hρ.cut7 he h7 (base_of h7 hlab he hA) (fun r hr ↦ hro r (by omega)) fun r hr b n hbn i hi ↦ ?_
  by_cases h15 : 15 ≤ r
  · exact more r h15 b n hbn i hi
  rw [seg_regions (B := B) hrs g (by omega)] at hbn
  obtain ⟨R, hR, o, rfl, hle, -⟩ := head_win he hg hcc hr hbn
  exact ⟨hρ.rd hR hle _ i hi, fun h ↦ absurd (hro r (by omega) (by omega)) h⟩

/-- Region 15 of a later cut, the page pointers' `Vec`, is the run's to read. -/
theorem pv15 (hρ : On ρ c) {cc : Nat} (hg : Ghosts c g cc) (hrs : B.rs.take 16 = entryRs ++ envRs ++ [(32, 24)]) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g)[15]? = some (b, n)) (d : DataMem) : ∀ i < n, ρ.Rd d (b + BitVec.ofNat 64 i) := by
  rw [Cut.regions_get, ← List.getElem?_take_of_lt (show 15 < 16 by decide), hrs] at hb
  cases hb
  intro i hi
  rw [hg.pv]
  exact hρ.reads d _ ⟨_, Call.pv_mem, inRange_at _ hi⟩

/-- **The regions of a later cut are the run's**: the others past the page pointers' `Vec` by `more`. -/
theorem cutM (hρ : On ρ c) (he : c.Entry) (hA : At2 k c.m0 frameSize c.Out H B P g st) (hrs : B.rs.take 16 = entryRs ++ envRs ++ [(32, 24)]) (hlab : B.labels = gotLs)
    (hro : ∀ r < 16, r ≠ 0 → r ∈ B.ro) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi)
    (more : ∀ r, 16 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → ∀ i < n,
      ρ.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ (r ∉ B.ro → ρ.Wr st.data.dmem (b + BitVec.ofNat 64 i))) :
    B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g := by
  have h15 : B.rs.take 15 = entryRs ++ envRs := by
    have := congrArg (List.take 15) hrs
    rwa [List.take_take, show min 15 16 = 15 from rfl] at this
  refine hρ.cut he hA h15 hlab (fun r hr ↦ hro r (by omega)) hg hcc fun r hr b n hbn i hi ↦ ?_
  by_cases h16 : 16 ≤ r
  · exact more r h16 b n hbn i hi
  obtain rfl : r = 15 := by omega
  exact ⟨hρ.pv15 hg hrs hbn _ i hi, fun h ↦ absurd (hro 15 (by decide) (by decide)) h⟩

/-- **A later cut without a window.** -/
theorem cut16 (hρ : On ρ c) (he : c.Entry) (hA : At2 k c.m0 frameSize c.Out H B P g st) (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)]) (hlab : B.labels = gotLs)
    (hro : ∀ r < 16, r ≠ 0 → r ∈ B.ro) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) : B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g :=
  hρ.cutM he hA (by rw [hrs]; rfl) hlab hro hg hcc fun r hr b n hbn ↦ by
    rw [Cut.regions_get, hrs, List.getElem?_eq_none (by simp [entryRs, envRs]; omega)] at hbn
    cases hbn

/-- **A segment's cut without a region past the closures'.** -/
theorem cut15 (hρ : On ρ c) (he : c.Entry) (hA : At2 k c.m0 frameSize c.Out H B P g st) (hrs : B.rs = entryRs ++ envRs) (hlab : B.labels = gotLs)
    (hro : ∀ r < 15, r ≠ 0 → r ∈ B.ro) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) : B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g :=
  hρ.cut he hA (by rw [hrs]; rfl) hlab hro hg hcc fun r hr b n hbn ↦ by
    rw [Cut.regions_get, hrs, List.getElem?_eq_none (by simp [entryRs, envRs]; omega)] at hbn
    cases hbn

variable [GPowTable T] [SharedGPowTable T]

/-- **A later cut whose windows lie in the segment's blocks.** -/
theorem cutB (hρ : On ρ c) (he : c.Entry) (hA : At2 k c.m0 frameSize c.Out H B P g st) (hrs : B.rs.take 16 = entryRs ++ envRs ++ [(32, 24)]) (hlab : B.labels = gotLs)
    (hro : ∀ r < 16, r ≠ 0 → r ∈ B.ro) {cc : Nat} (hg : Ghosts c g cc) (hcc : cc < c.hi) {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} (hmid : Mid c cc σ' bl xb F st.data)
    (hwin : ∀ r, 16 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) → ∃ q ∈ xb, ∀ i < n, InRange q.1 q.2 (b + BitVec.ofNat 64 i)) :
    B.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g :=
  hρ.cutM he hA hrs hlab hro hg hcc fun r hr b n hbn i hi ↦ by
    obtain ⟨q, hq, hin⟩ := hwin r hr b n hbn
    exact (hρ.block he hcc.le hmid hq (hin i hi)).imp_right fun h _ ↦ h

end

end On

end

end ProverX64V3Clmul.Execute.SegRun.Worker
