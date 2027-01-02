module

public import ProverAsm.Bus.X64.BodyKit.Transcript
public import ProverAsm.Contract.Bus.Rows.Kit
public import ProverX64V3Clmul.Runtime.AllocAbort
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# A walk that writes the frame alone

- `quiet_walk`: from a template with the frame and any other regions, for leaves that write the frame alone (`QuietLeaf`).
- `quiet_transcript`: the transcript across such a walk. `opens_live`: the openings' blocks, which the frame does not hold, are live at each cut.
- `refused_of`, `refused_sub`: a refused allocation of the code, or of a function that it calls.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The leaf writes the ranges `lim` of the frame and a callee's return address alone**, and has RSP at offset `o` of region `0`. -/
def QuietLeaf [LocalArea] (S : SState) (o : Nat) (lim : List (Nat × Nat)) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 (o : Nat))) && (writesWithin S ((0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) && lim.all fun r ↦ Nat.ble (r.2 + 8) frameSize)

/-- The words at offsets of the frame are aligned for a move of so many bytes. -/
def boundsOk [LocalArea] (bs : List (Nat × Nat)) : Bool := bs.all fun b ↦ [16, 32, 64].contains b.2 && (Nat.beq (b.1 % b.2) 0 && Nat.blt b.1 LocalArea.bytes)

/-- The bounds of a template, from offsets of the frame and alignments. -/
def frameBounds (bs : List (Nat × Nat)) : List (Sym × Nat) := bs.map fun b ↦ alignFactAt 0 (b.1 + 8) b.2

end

public section

theorem allOf_imp {α : Type} {P Q : α → Prop} (h : ∀ a, P a → Q a) : ∀ l : List α, AllOf P l → AllOf Q l
  | [], _ => trivial
  | a :: l, hl => ⟨h a hl.1, allOf_imp h l hl.2⟩

/-- The word of the bytes. -/
theorem ByteWord.word {d : DataMem} {a v : BitVec 64} (h : ByteWord d a 8 v) : ProverAsm.Runtime.WordAt d a 8 v.toNat := ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun i hi ↦ by
  rw [h i hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

section
variable [LocalArea] [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}

omit [LocalArea] [Host] in
/-- The ranges of a quiet leaf, as ranges of the frame. -/
theorem frOf_map (lim : List (Nat × Nat)) : frOf (lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) = lim := by
  induction lim with
  | nil => rfl
  | cons r l ih =>
    have h : frOf ((r :: l).map fun r ↦ (0, r.1 + 8, r.2 + 8)) = (r.1 + 8 - 8, r.2 + 8 - 8) :: frOf (l.map fun r ↦ (0, r.1 + 8, r.2 + 8)) := rfl
    rw [h, ih, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- The bounds of a template that are of the frame. -/
theorem frame_bounds (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hrs : A.regions g = frameReg m0 :: rs) {bs : List (Nat × Nat)} (hbs : boundsOk bs = true) :
    ∀ p ∈ frameBounds bs, (p.1.eval (A.envAt k g st.data)).toNat < p.2 := fun p hp' ↦ by
  obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hp'
  have := List.all_eq_true.mp hbs b hm
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.contains_iff_mem] at this
  exact frame_bound H (n := frameSize) (by show (A.regions g)[0]? = _; rw [hrs]; rfl) this.1 this.2.1 this.2.2

/-- **A walk whose leaves write the frame alone**, for a template with any bounds. At each leaf: what the cut keeps, the frame but for the leaf's ranges, and all memory off the stack as before. -/
theorem quiet_walk_of (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', QuietLeaf lf.S o lim = true ∧ o + f' = depth m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Reaches s0 st1 →
      KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st1.data → FrSame m0 lim st.data.dmem st1.data.dmem → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  refine tmpl_walk H h hpl hw hrs hr hp hpc hregs hwords hlab hal hv hb hret hs (allOf_imp (fun lf hc st1 hl hs1 ↦ ?_) lv cont)
  · obtain ⟨o, lim, f', hok, hof, hc⟩ := hc
    simp only [QuietLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨ok1, ok2, ok3⟩ := hok
    have hlim : ∀ p ∈ (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨rfl, Nat.le_add_left _ _⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp ok3 r hr)⟩
    obtain ⟨h1, h2, h3⟩ := tmpl_leaf H h hrs hr hp hl ok1 hof ok2 (fun p hp ↦ .inl (hlim p hp))
    change FrSame m0 ((0, 0) :: frOf (lim.map _)) _ _ at h2
    rw [frOf_map] at h2
    replace h2 : FrSame m0 lim st.data.dmem st1.data.dmem := fun i hi hr ↦ h2 i hi fun r hm ↦ (List.mem_cons.mp hm).elim (fun e ↦ e ▸ .inr (Nat.zero_le _)) (hr r)
    exact hc st1 hl hs1 h1 h2 fun q hq ↦ h3 q hq fun p hp' hne ↦ absurd (hlim p hp').1 hne

/-- **A walk whose leaves write the frame alone.** At each leaf: what the cut keeps, the frame but for the leaf's ranges, and all memory off the stack as before. -/
theorem quiet_walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : SepRo A.ro 1 rs) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) {bs : List (Nat × Nat)} (hb : A.bounds = frameBounds bs) (hbs : boundsOk bs = true)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', QuietLeaf lf.S o lim = true ∧ o + f' = depth m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Reaches s0 st1 →
      KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st1.data → FrSame m0 lim st.data.dmem st1.data.dmem → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  exact quiet_walk_of H h hpl hw hrs hr hp hpc hregs hwords hlab hal hv (hb ▸ frame_bounds H hrs hbs) hret hs cont

/-- **The transcript across a step that changes no memory off the stack.** -/
theorem quiet_transcript (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) {ps : BitVec 64} {t : PsArgs} (hps : PsIn rw ps t) {f : Nat} {m m' : MachineData} {l1 l2 : List (BitVec 64 × Nat)}
    {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {sp : Sponge} {bytes : List UInt8} (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) m)
    (hT : TranscriptIn σ' m.dmem ps t sp bytes pv) (hs : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) : TranscriptIn σ' m'.dmem ps t sp bytes pv := by
  refine TranscriptIn.keep hT (fun q ⟨r, hr, hq⟩ ↦ hs q fun hx ↦ ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live hT.2)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact H.stk_blocks hx (inl_reg ⟨_, hps.state, hq⟩)
  · unfold ProverAsm.Statement.TranscriptTier.PsHeap.blocks at hr
    rw [List.append_assoc] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hk.own_stk H (List.mem_append_left _ (List.mem_append_right _ hr)) hq hx
    · exact H.stk_blocks hx (inl_reg ⟨_, hps.opens _ hr, hq⟩)

/-- **The openings' blocks are live at each cut**: no call takes them. -/
theorem opens_live (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) {os : List (BitVec 64 × Nat)} (hr : ∀ b ∈ os, b ∈ rw) (hl : ∀ b ∈ os, b ∈ σ.live) {f : Nat} {m : MachineData}
    (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) : ∀ b ∈ os, b ∈ σ'.live := fun b hb ↦ by
  have hpos := (H.rt.2.2.1.2.2 b (hl b hb)).2.2.2.2.1
  have hq := inRange_self (a := b.1) hpos
  refine h.run.2.1 b (hl b hb) (fun hx ↦ ?_) fun hx ↦ H.rw_blocks ⟨b, hr b hb, hq⟩ ⟨b, hx, hq⟩
  obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
  exact (H.rw_rt ⟨b, hr b hb, hq⟩).2 (.inr (.inr ⟨i, List.mem_range.mp hi, by rw [e]; exact hq⟩))

/-- **A refused allocation of the code `F`**: the library call at directive `i` of the allocation `l` answered a refusal, and the run is at the stop's entry. -/
theorem refused_of {F : List Directive} {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hm : ((callsIn F 0 F.length).contains (i, some l)) = true) (hl : allocOf.lookup l = some (f, fails))
    (hx : RefusedExit st) (ha : AnsweredVia s0 f (Host.addrOf (k + (i + 1))) fails (fun _ _ ↦ True) st) : StageStop (stageOf F k 0 F.length) s0 st :=
  .lib (c := ⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩) (List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨(i, some l), List.contains_iff_mem.mp hm, rfl⟩, by simp only [hl, Option.map_some]⟩) hx ha

/-- A refused allocation inside a function that the code `F` calls. -/
theorem refused_sub {F : List Directive} {l : Label} {c : MachineState} (hm : (((callsIn F 0 F.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains l = true) (hr : Reaches s0 c)
    (hpc : c.pc = Kraken.label! l) (hr' : Reaches c st) (h : ProverX64V3Clmul.Runtime.AllocAbort st) : StageStop (stageOf F k 0 F.length) s0 st :=
  .sub (d := SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort) (List.mem_map.mpr ⟨l, List.mem_dedup.mpr (List.contains_iff_mem.mp hm), rfl⟩) hr hpc ⟨hr', h⟩

end

end

end ProverAsm.Bus.X64.BodyKit
