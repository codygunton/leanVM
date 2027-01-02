module

public import ProverAsm.Bus.X64.Products.Kit.Entry
public import ProverAsm.Bus.X64.Products.Kit.Transcript
public import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm
import ProverAsm.Bus.X64.Products.Scalars
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# A walk that writes the frame alone

- `quiet_walk`: from a template with the frame and any other regions, for leaves that write the frame alone (`QuietLeaf`).
- `run8`: consecutive words of the frame; `run8_in`: what they ask. `frame_es`: scalars in the frame, from their words.
- `refused_sub`: a refused allocation inside a function that `prove_products_with` calls.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The leaf writes the ranges `lim` of the frame alone**, and has RSP at offset `o` of region `0`. -/
def QuietLeaf (S : SState) (o : Nat) (lim : List (Nat × Nat)) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 (o : Nat))) && (writesWithin S (lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) && lim.all fun r ↦ Nat.ble (r.2 + 8) frameSize)

/-- The `n` words from `o` of the frame are the ghosts from `g`. -/
def run8 (o g n : Nat) : List Write := (List.range n).map fun i ↦ fw (o + 8 * i) (.var (g + i))

/-- The words at offsets of the frame are aligned for a move of so many bytes. -/
def boundsOk (bs : List (Nat × Nat)) : Bool := bs.all fun b ↦ [16, 32, 64].contains b.2 && (Nat.beq (b.1 % b.2) 0 && Nat.blt b.1 3072)

/-- The bounds of a template, from offsets of the frame and alignments. -/
def frameBounds (bs : List (Nat × Nat)) : List (Sym × Nat) := bs.map fun b ↦ alignFactAt 0 (b.1 + 8) b.2

end

public section

/-- The word of the bytes. -/
theorem ByteWord.word {d : DataMem} {a v : BitVec 64} (h : ByteWord d a 8 v) : ProverAsm.Runtime.WordAt d a 8 v.toNat := ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun i hi ↦ by
  rw [h i hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}

omit [Host] in
/-- The ranges of a quiet leaf, as ranges of the frame. -/
theorem frOf_map (lim : List (Nat × Nat)) : frOf (lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) = lim := by
  induction lim with
  | nil => rfl
  | cons r l ih =>
    have h : frOf ((r :: l).map fun r ↦ (0, r.1 + 8, r.2 + 8)) = (r.1 + 8 - 8, r.2 + 8 - 8) :: frOf (l.map fun r ↦ (0, r.1 + 8, r.2 + 8)) := rfl
    rw [h, ih, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- **A walk whose leaves write the frame alone.** At each leaf: what the cut keeps, the frame but for the leaf's ranges, and all memory off the stack as before. -/
theorem quiet_walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) {bs : List (Nat × Nat)} (hb : A.bounds = frameBounds bs) (hbs : boundsOk bs = true)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', QuietLeaf lf.S o lim = true ∧ o + f' = depth m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Reaches s0 st1 →
      KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines' own st1.data → FrSame m0 lim st.data.dmem st1.data.dmem → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  refine tmpl_walk H h hpl hw hrs hr hp hpc hregs hwords hlab hal hv (fun p hp' ↦ ?_) hret hs (Begin.allOf_imp (fun lf hc st1 hl hs1 ↦ ?_) lv cont)
  · rw [hb] at hp'
    obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hp'
    have := List.all_eq_true.mp hbs b hm
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.contains_iff_mem] at this
    exact frame_bound H (n := frameSize) (by show (A.regions g)[0]? = _; rw [hrs]; rfl) this.1 this.2.1 this.2.2
  · obtain ⟨o, lim, f', hok, hof, hc⟩ := hc
    simp only [QuietLeaf, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨ok1, ok2, ok3⟩ := hok
    have hlim : ∀ p ∈ lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp ok3 r hr)⟩
    obtain ⟨h1, h2, h3⟩ := tmpl_leaf H h hrs hr hp hl ok1 hof ok2 (fun p hp ↦ .inl (hlim p hp))
    rw [frOf_map] at h2
    exact hc st1 hl hs1 h1 h2 fun q hq ↦ h3 q hq fun p hp' hne ↦ absurd (hlim p hp').1 hne

/-- **Consecutive words of the frame**, as a template asks them. -/
theorem run8_in (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hrs : A.regions g = frameReg m0 :: rs) {o v n : Nat} (h : ∀ i < n, ByteWord st.data.dmem (gf m0 (o + 8 * i)) 8 (g (v + i))) :
    ∀ w ∈ run8 o v n, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)) := fun w hw ↦ by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
  exact frame_in H hrs (h i (List.mem_range.mp hi))

/-- **Scalars in the frame**, from their words. -/
theorem frame_es (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) {d : DataMem} {o : Nat} {xs : List E} (ho : o + 24 * xs.length ≤ 3072)
    (h : ∀ e < xs.length, ∀ m < 3, ProverAsm.Runtime.WordAt d (gf m0 (o + (24 * e + 8 * m))) 8 (lwk m (xs.getD e 0)).toNat) : EsAt d (gf m0 o) xs :=
  esAt_of_words (gf_wrap H ho) fun e he m hm ↦ by rw [← gf_add]; exact h e he m hm

omit [Host] in
/-- The words of scalars in the frame. -/
theorem es_frame {d : DataMem} {o : Nat} {xs : List E} (h : EsAt d (gf m0 o) xs) {e m : Nat} (he : e < xs.length) (hm : m < 3) : ProverAsm.Runtime.WordAt d (gf m0 (o + (24 * e + 8 * m))) 8 (lwk m (xs.getD e 0)).toNat := by
  rw [gf_add]
  exact esAt_words h he hm

/-- **The transcript across a step that changes no memory off the stack.** -/
theorem quiet_transcript (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) {ps : BitVec 64} {t : PsArgs} (hps : PsIn rw ps t) {f : Nat} {m m' : MachineData} {l1 l2 : List (BitVec 64 × Nat)}
    {pv : ProverAsm.Statement.TranscriptTier.VecHdr} {sp : Sponge} {bytes : List UInt8} (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' (l1 ++ pv.block 1 ++ l2) m)
    (hT : TranscriptIn σ' m.dmem ps t sp bytes pv) (hs : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) : TranscriptIn σ' m'.dmem ps t sp bytes pv := by
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep hT (fun q ⟨r, hr, hq⟩ ↦ hs q fun hx ↦ ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live hT.2)
  rcases List.mem_cons.mp hr with rfl | hr
  · exact H.stk_blocks hx (inl_reg ⟨_, hps.state, hq⟩)
  · unfold ProverAsm.Statement.TranscriptTier.PsHeap.blocks at hr
    rw [List.append_assoc] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hk.own_stk H (List.mem_append_left _ (List.mem_append_right _ hr)) hq hx
    · exact H.stk_blocks hx (inl_reg ⟨_, hps.opens _ hr, hq⟩)

omit [Host] in
/-- **The `ProverState` is in the regions that the body writes**, with its openings' blocks. -/
theorem psIn (g : ProductsArgs) (m0 : MachineData) : PsIn (Kit.written g m0) (reg m0 .rdx) g.ps := ⟨List.mem_append_left _ (.tail _ (.tail _ (.head _))), fun _ hb ↦ List.mem_append_right _ hb⟩

/-- A refused allocation inside a function that the code `F` calls. -/
theorem refused_sub_of {F : List Directive} {l : Label} {c : MachineState} (hm : (((callsIn F 0 F.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains l = true) (hr : Reaches s0 c)
    (hpc : c.pc = Kraken.label! l) (hr' : Reaches c st) (h : ProverX64V3Clmul.Runtime.AllocAbort st) : StageStop (stageOf F k 0 F.length) s0 st :=
  .sub (d := SubSite.place l ProverX64V3Clmul.Runtime.AllocAbort) (List.mem_map.mpr ⟨l, List.mem_dedup.mpr (List.contains_iff_mem.mp hm), rfl⟩) hr hpc ⟨hr', h⟩

omit [Host] in
/-- The functions of `prove_products_with`'s calls that may stop at a refused allocation. -/
theorem sub_sites : ∀ l ∈ [ProverAsm.Statement.TranscriptTier.reserveSym, ProverAsm.Statement.TranscriptTier.addScalarSym],
    (((callsIn productsCode 0 productsCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains l = true :=
  List.all_eq_true.mp (by set_option maxRecDepth 100000 in decide +kernel : ([ProverAsm.Statement.TranscriptTier.reserveSym, ProverAsm.Statement.TranscriptTier.addScalarSym].all fun l ↦
    (((callsIn productsCode 0 productsCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains l) = true)

/-- **A refused allocation inside `do_reserve_and_handle` or `add_scalar`.** -/
theorem refused_sub {l : Label} {c : MachineState} (hm : l ∈ [ProverAsm.Statement.TranscriptTier.reserveSym, ProverAsm.Statement.TranscriptTier.addScalarSym]) (hr : Reaches s0 c)
    (hpc : c.pc = Kraken.label! l) (hr' : Reaches c st) (h : ProverX64V3Clmul.Runtime.AllocAbort st) : ProductsRefused k s0 st := refused_sub_of (sub_sites l hm) hr hpc hr' h

end

end

end ProverAsm.Bus.X64.Products.Kit
