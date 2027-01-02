module

public import ProverAsm.Bus.X64.Products.Kit.Stage
public import ProverAsm.Bus.X64.Products.Kit.Stops
public import ProverAsm.Bus.X64.Products.Frame
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Push.Site
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# A stretch of `prove_products_with` from a state that stays known

- `Path`: what a stretch keeps since the state `h0`. It writes the ranges `L` of the frame alone, and it leaves the blocks `hold`, RBP and R13 as they were.
- `Path.run`: a walk. `Path.after`: a call. `Path.draw`: a challenge is drawn. `Path.send`: a call of `add_scalar`. `Path.free_if`: a buffer is freed, if it is not empty.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack duplexSym addScalarSym addScalarStack rcSize RcAt psSize VecHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- Each range of `L1` is empty or lies in one of `L`. -/
def within (L1 L : List (Nat × Nat)) : Bool := L1.all fun r ↦ Nat.ble r.2 r.1 || L.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2

/-- **What a stretch keeps since `h0`**: the cut's facts at the depth `f`, with the blocks `l1`, the proof's and `l2`; the transcript; RBP and R13; the frame but for `L`; the blocks `hold`. -/
structure Path [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (ps : BitVec 64) (t : PsArgs)
    (L : List (Nat × Nat)) (hold : List (BitVec 64 × Nat)) (h0 : MachineData) (lines : Nat → BitVec 64 × Nat) (f : Nat) (l1 l2 : List (BitVec 64 × Nat)) (σ' : RtState) (pv : VecHdr) (sp : Sponge) (bytes : List UInt8)
    (m : MachineData) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) m
  rbp : reg m .rbp = reg h0 .rbp
  r13 : reg m .r13 = reg h0 .r13
  frame : FrSame m0 L h0.dmem m.dmem
  sub : ∀ b ∈ hold, b ∈ l1 ++ l2
  own : OwnSame hold h0.dmem m.dmem
  tr : TranscriptIn σ' m.dmem ps t sp bytes pv

/-- **The leaf writes the ranges `lim` of the frame alone**, and a return address; `lim` is in `L`. It has RSP at offset `o` of region `0`, and RBP and R13 as they were. -/
def PathLeaf (S : SState) (o : Nat) (lim L : List (Nat × Nat)) : Bool :=
  (decide (S.reg .rsp = some (.ptr 0 (o : Nat))) && (writesWithin S ((0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) && lim.all fun r ↦ Nat.ble (r.2 + 8) frameSize)) && (within lim L && (decide (S.reg .rbp = some (.reg .rbp)) && decide (S.reg .r13 = some (.reg .r13))))

/-- The registers that the leaf leaves as the template `A` has them. -/
def sameRegs (A : Cut2) (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ decide (S.reg r = some ((A.regs.lookup r).getD (.reg r)))

/-- A template with the frame and the first word of the `ProverState`, which says that no challenge waits. -/
def drawCut (i ret : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 8)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := ⟨1, 0, 8, .lit 0⟩ :: ws
  ret := ret

/-- A template that ends at a call of `free` or after it: the buffer's capacity is at the word `o` of the frame, and its address after it. Region 1 is the GOT slot. -/
def freeCut (i ret o : Nat) (xs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 8)]
  regs := (.rsp, .ptr 0 8) :: xs
  words := ⟨1, 0, 8, .label "free"⟩ :: fw o (.var 20) :: fw (o + 8) (.var 21) :: ws
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret

/-- The leaf of a draw: the call of `duplex` with the place `o` of the frame for the challenge. -/
def drawOk (A : Cut2) (S : SState) (o : Nat) (rs : List Reg64) : Bool :=
  (decide (S.reg .rsp = some (.ptr 0 (0 : Nat))) && decide (S.reg .rdi = some (.ptr 0 ((o + 8 : Nat) : Int))) && decide (S.reg .rsi = some (.ptr 1 0))) &&
    (writesWithin S [(0, 0, 8), (1, 0, 8)] && hasWord A S 1 0 (.lit 0) && sameRegs A S (.rbp :: .r13 :: rs) && rs.all calleeSaved)

/-- The leaf of a send: the call of `add_scalar` with the `ProverState` and the scalar at `o`. -/
def sendOk (A : Cut2) (S : SState) (o : Nat) (p : Sym) (lim L : List (Nat × Nat)) (rs : List Reg64) : Bool :=
  PathLeaf S 0 lim L && (decide (S.reg .rdi = some p) && decide (S.reg .rsi = some (.ptr 0 ((o + 8 : Nat) : Int)))) && (sameRegs A S rs && rs.all calleeSaved)

end

public section

theorem within_sub {L1 L : List (Nat × Nat)} (h : within L1 L = true) {i : Nat} (hi : ∀ r ∈ L, i < r.1 ∨ r.2 ≤ i) : ∀ r ∈ L1, i < r.1 ∨ r.2 ≤ i := fun r hr ↦ by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, Bool.and_eq_true] at this
  rcases this with h1 | ⟨r', hr', h1, h2⟩
  · omega
  · have := hi r' hr'; omega

/-- The return address and a word of region 1 are none of the frame's ranges. -/
theorem within_empty (L : List (Nat × Nat)) : within (frOf [(0, 0, 8), (1, 0, 8)]) L = true := by
  rw [show frOf [(0, 0, 8), (1, 0, 8)] = [(0, 0)] from rfl]
  simp [within]

theorem FrSame.into {m0 : MachineData} {L L1 : List (Nat × Nat)} {d d' d'' : DataMem} (h : FrSame m0 L d d') (h' : FrSame m0 L1 d' d'') (hs : within L1 L = true) : FrSame m0 L d d'' := fun i hi hL ↦
  (h' i hi (within_sub hs hL)).trans (h i hi hL)

theorem lookup_mem : ∀ {l : List (Reg64 × Sym)} {r : Reg64} {v : Sym}, l.lookup r = some v → (r, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: l, r, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      rw [Reg64.eq_of_beq e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem nib_word : ∀ u < 2, ∀ i < 8, reduceNibbles[8 * u + i]? = some (Sym.byteOf (BitVec.ofNat 64 ([ProverAsm.Field.Lanes.tab0, ProverAsm.Field.Lanes.tab1].getD u 0)) i) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold hold' : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {f : Nat} {l1 l2 l1' l2' : List (BitVec 64 × Nat)} {pv pv' : VecHdr}
  {sp sp' : Sponge} {bytes bytes' : List UInt8} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0

/-- The stretch starts. -/
theorem Path.start (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines (l1 ++ pv.block 1 ++ l2) h0) (hT : TranscriptIn σ' h0.dmem ps t sp bytes pv) (hs : ∀ b ∈ hold, b ∈ l1 ++ l2) :
    Path' L hold h0 lines f l1 l2 σ' pv sp bytes h0 := ⟨hk, rfl, rfl, fun _ _ _ ↦ rfl, hs, fun _ _ _ _ ↦ rfl, hT⟩

/-- A stretch that writes less. -/
theorem Path.widen {m : MachineData} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) {L' : List (Nat × Nat)} (h : within L L' = true) : Path' L' hold h0 lines f l1 l2 σ' pv sp bytes m :=
  ⟨P.kept, P.rbp, P.r13, P.frame.mono h, P.sub, P.own, P.tr⟩

/-- A stretch after a stretch. -/
theorem Path.trans {m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {σ1 : RtState} {l1' l2' : List (BitVec 64 × Nat)} {pv' : VecHdr} {sp' : Sponge} {bytes' : List UInt8} {L' : List (Nat × Nat)} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m)
    (P' : Path' L' hold m lines' f l1' l2' σ1 pv' sp' bytes' m') (h : within L' L = true) : Path' L hold h0 lines' f l1' l2' σ1 pv' sp' bytes' m' :=
  ⟨P'.kept, P'.rbp.trans P.rbp, P'.r13.trans P.r13, P.frame.into P'.frame h, P'.sub, P.own.trans P'.own, P'.tr⟩

theorem Path.mem {m : MachineData} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) {b : BitVec 64 × Nat} (hb : b ∈ hold) : b ∈ l1 ++ pv.block 1 ++ l2 :=
  (List.mem_append.mp (P.sub b hb)).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)

/-- Less is held. -/
theorem Path.less {m : MachineData} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) (h : ∀ b ∈ hold', b ∈ hold) : Path' L hold' h0 lines f l1 l2 σ' pv sp bytes m :=
  ⟨P.kept, P.rbp, P.r13, P.frame, fun b hb ↦ P.sub b (h b hb), P.own.sub h, P.tr⟩

/-- More of the frame may change. -/
theorem Path.wide {m : MachineData} {L' : List (Nat × Nat)} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) (h : within L L' = true) : Path' L' hold h0 lines f l1 l2 σ' pv sp bytes m :=
  ⟨P.kept, P.rbp, P.r13, FrSame.into (fun _ _ _ ↦ rfl) P.frame h, P.sub, P.own, P.tr⟩

/-- **One stretch after another.** -/
theorem Path.join {m m' : MachineData} {L' : List (Nat × Nat)} {lines' : Nat → BitVec 64 × Nat} {f' : Nat} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) (P' : Path' L' hold' m lines' f' l1' l2' σ'' pv' sp' bytes' m') (hh : ∀ b ∈ hold, b ∈ hold')
    (hL : within L' L = true) : Path' L hold h0 lines' f' l1' l2' σ'' pv' sp' bytes' m' :=
  ⟨P'.kept, P'.rbp.trans P.rbp, P'.r13.trans P.r13, P.frame.into P'.frame hL, fun b hb ↦ P'.sub b (hh b hb), P.own.trans (P'.own.sub hh), P'.tr⟩

/-- A register that the leaf leaves alone. -/
theorem same_reg (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data)) {lf : Leaf} {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) {rs : List Reg64} (h : sameRegs A lf.S rs = true)
    {r : Reg64} (hr : r ∈ rs) : reg st1.data r = reg st.data r := by
  have h1 := of_decide_eq_true (List.all_eq_true.mp h r hr)
  refine (tmpl_reg hl h1).trans ?_
  cases hx : A.regs.lookup r with
  | none => rfl
  | some v =>
    exact (hregs (r, v) (lookup_mem hx)).symm

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t)
include H hps

omit H hps in
/-- No held block has a byte that is only read. -/
theorem ro_own {ts own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) (Rt : RoAt S σ T pool wp tb cell sc blocks rw m0 ts) {b : BitVec 64 × Nat} (hb : b ∈ own) {q : BitVec 64}
    (hq : InRegions ts q) : ¬ InRange b.1 b.2 q := fun hx ↦ by
  obtain ⟨h1, h2, -, -⟩ := Rt.free q hq
  obtain ⟨r, hr, hin⟩ := hq
  rcases hk.own_src hb hx with h3 | ⟨r', hr', h3⟩
  · exact h3.elim h1 fun h3 ↦ h3.elim (not_none_of_some (mapped_in (Rt.map r hr) hin)) fun ⟨i, hi, hl⟩ ↦ h2 (inl_reg (line_region hi hl))
  · exact h2 ⟨r', List.mem_append_right _ (List.mem_append_right _ hr'), h3⟩

omit hps in
/-- The frame's aligned words. -/
theorem bounds_ok {d : MachineData} (hrs : A.regions g = frameReg m0 :: rs) {bs : List (Nat × Nat)} (hbs : boundsOk bs = true) : ∀ p ∈ frameBounds bs, (p.1.eval (A.envAt k g d)).toNat < p.2 := fun p hp' ↦ by
  obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hp'
  have := List.all_eq_true.mp hbs b hm
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, List.contains_iff_mem] at this
  exact frame_bound H (n := frameSize) (by show (A.regions g)[0]? = _; rw [hrs]; rfl) this.1 this.2.1 this.2.2

omit hps in
/-- **The table of the reduction** is in place, and none of the stack. -/
theorem table_seen {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) (Rt : RoAt S σ T pool wp tb cell sc blocks rw m0 (tableRegions [(".LCPI384_6", reduceNibbles)]))
    (hT : TablesAt m0 S [(".LCPI384_6", reduceNibbles)]) : Seen S m0 m.dmem ((Kraken.label! ".LCPI384_6").toBitVec, 16) ∧ (Kraken.label! ".LCPI384_6").toBitVec.toNat % 16 = 0 ∧
      ∀ u < 2, ByteWord m.dmem ((Kraken.label! ".LCPI384_6").toBitVec + BitVec.ofNat 64 (8 * u)) 8 (BitVec.ofNat 64 ([ProverAsm.Field.Lanes.tab0, ProverAsm.Field.Lanes.tab1].getD u 0)) := by
  have hmem : ((Kraken.label! ".LCPI384_6").toBitVec, 16) ∈ tableRegions [(".LCPI384_6", reduceNibbles)] := List.mem_singleton_self _
  have hnow := fun q (hq : InRange (Kraken.label! ".LCPI384_6").toBitVec 16 q) ↦ Rt.now H hk ⟨_, hmem, hq⟩
  have htab := hT (".LCPI384_6", reduceNibbles) (List.mem_singleton_self _)
  refine ⟨⟨Nat.succ_pos _, (Rt.off _ hmem).1, fun i hi ↦ (hnow _ (inRange_lt' hi)).2.1, fun q hq ↦ (hnow q hq).2.2.2.2.2⟩, by have := htab.1.2; rwa [show tableAlign ".LCPI384_6" = 16 by decide +kernel] at this, fun u hu i hi ↦ ?_⟩
  have hlt : 8 * u + i < reduceNibbles.length := by show _ < 16; omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, (hnow _ (inRange_lt' (by omega))).1]
  refine (htab.1.1 (8 * u + i) hlt).trans ?_
  rw [← List.getElem?_eq_getElem]
  exact nib_word u hu i hi

/-- **A walk of the stretch.** At each leaf: the stretch goes on, with the frame but for the leaf's ranges and all memory off the stack as before. -/
theorem Path.run (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {code : List Directive} (hpl : Placed code k)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, ByteWord st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k g st.data)))
    (hlab : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', PathLeaf lf.S o lim L = true ∧ o + f' = depth m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Reaches s0 st1 →
      Path' L hold h0 lines f' l1 l2 σ' pv sp bytes st1.data → FrSame m0 lim st.data.dmem st1.data.dmem → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
        Eventually (step1 Host.exe) R st1) lv) : Eventually (step1 Host.exe) R st := by
  refine tmpl_walk H P.kept hpl hw hrs hr hp hpc hregs hwords hlab hal hv hb hret hs (Begin.allOf_imp (fun lf ⟨o, lim, f', h1, h2, hc⟩ st1 hl hs1 ↦ ?_) lv cont)
  simp only [PathLeaf, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨o1, o2, o3⟩, q2, q3, q4⟩ := h1
  have hlim : ∀ p ∈ (0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8), p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨rfl, by decide⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact ⟨rfl, Nat.le_of_ble_eq_true (List.all_eq_true.mp o3 r hr)⟩
  obtain ⟨k1, f1, q1⟩ := tmpl_leaf H P.kept hrs hr hp hl o1 h2 o2 (fun p hp ↦ .inl (hlim p hp))
  have f1 : FrSame m0 lim st.data.dmem st1.data.dmem := fun i hi hL ↦ f1 i hi fun r hr ↦ by
    have e : frOf ((0, 0, 8) :: lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) = (0, 0) :: frOf (lim.map fun r ↦ (0, r.1 + 8, r.2 + 8)) := rfl
    rw [e, frOf_map] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inr (Nat.zero_le _)
    · exact hL r hr
  have s1 : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ q1 q hq fun p hp' hne ↦ absurd (hlim p hp').1 hne
  exact hc st1 hl hs1 ⟨k1, (tmpl_reg hl q3).trans P.rbp, (tmpl_reg hl q4).trans P.r13, P.frame.into f1 q2, P.sub, P.own.trans fun b hb q hq ↦ s1 q (P.kept.own_stk H (P.mem hb) hq),
    quiet_transcript H hps P.kept P.tr s1⟩ f1 s1

/-- **A leaf that writes the block `c` besides the frame.** -/
theorem Path.leaf (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) (hrs : A.regions g = frameReg m0 :: rs) (hr : ∀ r ∈ rs, Seen S m0 st.data.dmem r)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) {lf : Leaf} {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) {o f' : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = depth m0 + 8)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true) {c : BitVec 64 × Nat} (hc : c ∈ l1 ++ l2) (hcn : c ∉ hold) (hL : within (frOf lim) L = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ frameSize) ∨ (p.1 ≠ 0 ∧ ∀ b n, (A.regions g)[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRange c.1 c.2 q))
    (hb : lf.S.reg .rbp = some (.reg .rbp)) (h13 : lf.S.reg .r13 = some (.reg .r13)) :
    Path' L hold h0 lines f' l1 l2 σ' pv sp bytes st1.data ∧ FrSame m0 (frOf lim) st.data.dmem st1.data.dmem ∧ ∀ q, ¬ scratchRet m0 S q → ¬ InRange c.1 c.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := by
  have mid : ∀ x ∈ l1 ++ l2, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have hcm := mid c hc
  obtain ⟨k1, f1, q1⟩ := tmpl_leaf H P.kept hrs hr hp hl hsp ho hw fun p hp' ↦ (hlim p hp').imp_right fun ⟨h1, h2⟩ ↦ ⟨h1, fun b n hb ↦ ⟨(h2 b n hb).1, fun q hq ↦ .inr ⟨c, hcm, (h2 b n hb).2 q hq⟩⟩⟩
  have s1 : ∀ q, ¬ scratchRet m0 S q → ¬ InRange c.1 c.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ q1 q h1 fun p hp' hne b n hb hx ↦ by
    obtain ⟨-, h3⟩ := (hlim p hp').resolve_left fun h ↦ hne h.1
    obtain ⟨h4, h5⟩ := h3 b n hb
    have hm : (b, n) ∈ A.regions g := List.mem_of_getElem? hb
    rw [hrs] at hm
    have hnw : NoWrap b n := (List.mem_cons.mp hm).elim (fun e ↦ by have := frameReg_wrap H; rw [← e] at this; exact this) fun h ↦ (hr _ h).noWrap
    exact h2 (h5 q ((inRange_iff hnw).mpr (by omega)))
  have hnd := own_nodup P.kept
  have pc : ∀ x ∈ pv.block 1, x ≠ c := fun x hx e ↦ by
    have h1 := List.nodup_append.mp hnd
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hc).elim (fun h ↦ h2.2.2 c h x hx e.symm) fun h ↦ h1.2.2 x (List.mem_append_right _ hx) c h e
  refine ⟨⟨k1, (tmpl_reg hl hb).trans P.rbp, (tmpl_reg hl h13).trans P.r13, P.frame.into f1 hL, P.sub, P.own.trans fun b hb q hq ↦ s1 q (P.kept.own_stk H (P.mem hb) hq) fun hx ↦ hcn (own_eq P.kept (P.mem hb) hcm hq hx ▸ hb), ?_⟩, f1, s1⟩
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep P.tr (fun q ⟨r, hr, hq⟩ ↦ ?_) (ProverAsm.Transcript.X64Tier.ProverStateAt.live P.tr.2)
  rcases ps_blocks hps hr with hr | hr
  · exact s1 q (fun hx ↦ H.stk_blocks hx (inl_reg ⟨r, hr, hq⟩)) fun hx ↦ P.kept.own_rw H hcm hx ⟨r, hr, hq⟩
  · have hm : r ∈ l1 ++ pv.block 1 ++ l2 := List.mem_append_left _ (List.mem_append_right _ hr)
    exact s1 q (P.kept.own_stk H hm hq) fun hx ↦ pc r hr (own_eq P.kept hm hcm hq hx)

omit H hps in
/-- **A call of the stretch**: the blocks that the callee left alone are still held. -/
theorem Path.after {st1 st2 : MachineState} {l : Label} {L1 : List (Nat × Nat)} {kp : List (BitVec 64 × Nat)} {V : BitVec 64 → Prop} {lines' : Nat → BitVec 64 × Nat}
    (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes st1.data) (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (l1' ++ pv'.block 1 ++ l2') st2.data) (ha : After m0 rw s0 st1 l L1 kp st2 V)
    (hL : within L1 L = true) (h1 : ∀ b ∈ hold', b ∈ hold) (h2 : ∀ b ∈ hold', b ∈ kp) (h3 : ∀ b ∈ hold', b ∈ l1' ++ l2') (hT : TranscriptIn σ'' st2.data.dmem ps t sp' bytes' pv') :
    Path' L hold' h0 lines' (depth m0) l1' l2' σ'' pv' sp' bytes' st2.data :=
  ⟨hk, (ha.regs .rbp rfl).trans P.rbp, (ha.regs .r13 rfl).trans P.r13, P.frame.into ha.frame hL, h3, (P.own.sub h1).trans (ha.blocks.sub h2), hT⟩

set_option maxHeartbeats 1000000 in
/-- **A challenge is drawn** to the place `o` of the frame. -/
theorem Path.draw (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc blocks rw m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)]) (hrc : RcAt m0.dmem)
    (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {code : List Directive} (hpl : Placed code k) {i ret o : Nat} {xs : List (Reg64 × Sym)} {ws : List Write} {vs : List (BitVec 64)} (ho : o + 24 ≤ 3072)
    {jt : List (Nat × Nat)} {cuts : List Nat} {S0 : SState} (hw : NativeRustcX64.Sym.run code jt cuts (drawCut i ret xs ws).i (drawCut i ret xs ws).S = some [⟨[], S0, .call duplexSym ret⟩]) {keep : List Reg64}
    (hok : drawOk (drawCut i ret xs ws) S0 o keep = true) (hL : within [(o, o + 24)] L = true) (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ xs, reg st.data p.1 = p.2.eval ((drawCut i ret xs ws).envAt k (ghosts m0 (ps :: vs)) st.data))
    (hwords : ∀ w ∈ ws, ByteWord st.data.dmem (((drawCut i ret xs ws).envAt k (ghosts m0 (ps :: vs)) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval ((drawCut i ret xs ws).envAt k (ghosts m0 (ps :: vs)) st.data)))
    (hs : Reaches s0 st)
    (cont : ∀ st2, st2.pc = Host.addrOf (k + ret) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv (sampled sp).2 bytes st2.data → EsAt st2.data.dmem (gf m0 o) [(sampled sp).1] →
      FrSame m0 [(o, o + 24)] st.data.dmem st2.data.dmem → (∀ r ∈ keep, reg st2.data r = reg st.data r) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  simp only [drawOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, ⟨⟨o4, o5⟩, o6⟩, o7⟩ := hok
  have s1 : Seen S m0 st.data.dmem (ps, 8) := by
    have s0 : Seen S m0 st.data.dmem (ps, psSize) := rw_seen H P.kept hps.state (r := (ps, psSize)) (Nat.zero_lt_succ 287)
    have := s0.part (o := 0) (k := 8) (show 0 + 8 ≤ psSize by decide) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hrs : (drawCut i ret xs ws).regions (ghosts m0 (ps :: vs)) = frameReg m0 :: [(ps, 8)] := rfl
  have hseen : ∀ r ∈ [(ps, 8)], Seen S m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact s1
  have tag : ProverAsm.Runtime.WordAt st.data.dmem ps 8 0 := Push.tag_word P.tr
  have b1 : ((drawCut i ret xs ws).envAt k (ghosts m0 (ps :: vs)) st.data).base 1 = ps := base_at (i := 0) hrs rfl
  have hregs' : ∀ p ∈ (drawCut i ret xs ws).regs, reg st.data p.1 = p.2.eval ((drawCut i ret xs ws).envAt k (ghosts m0 (ps :: vs)) st.data) := fun p hp' ↦ by
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact hregs p hp'
  have inps : ∀ q, InRange ps 8 q → InRange ps psSize q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  refine tmpl_walk H P.kept hpl hw hrs hseen (List.pairwise_singleton _ _) hpc hregs' (fun w hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨rfl, trivial⟩ hs
    ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · rw [b1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact .ofNat tag
    · exact hwords w hw'
  obtain ⟨k1, f1, q1⟩ := tmpl_leaf H P.kept hrs hseen (List.pairwise_singleton _ _) hl1 o1 (f' := depth m0 + 8) (by omega) o4 (fun p hp' ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · refine .inr ⟨by decide, fun b n hb ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, 8) = some (b, n) from hb))
      exact ⟨le_rfl, fun q hq ↦ .inl ⟨_, hps.state, inps q hq⟩⟩)
  -- The tag is written as it was.
  have same : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    by_cases hx : InRange ps 8 q
    · have h1 := ByteWord.ofNat (leaf_word hl1.1 o5 (show ((drawCut i ret xs ws).regions _)[1]? = some (ps, 8) from rfl)) (q - ps).toNat hx
      have h2 := ByteWord.ofNat tag (q - ps).toNat hx
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eq_add_off] at h1
      rw [eq_add_off] at h2
      exact h1.trans h2.symm
    · refine q1 q hq fun p hp' hne b n hb hy ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact hne rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, 8) = some (b, n) from hb))
        exact hx ((inRange_iff s1.noWrap).mpr (by simp only at hy; omega))
  have rg := fun {r} (hr : r ∈ (.rbp :: .r13 :: keep : List Reg64)) ↦ same_reg hregs' hl1 o6 hr
  have P1 : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st1.data := ⟨k1, (rg (.head _)).trans P.rbp, (rg (.tail _ (.head _))).trans P.r13, P.frame.into f1 (within_empty L), P.sub,
    P.own.trans fun b hb q hq ↦ same q (P.kept.own_stk H (P.mem hb) hq), quiet_transcript H hps P.kept P.tr same⟩
  refine duplex_step H hD hDS Rc hrc hps k1 hl1.2.2.1 (o := o) ((tmpl_reg hl1 o2).trans (frame_ptr H hrs o)) ho ((tmpl_reg hl1 o3).trans ?_) P1.tr hs1 fun st2 k2 ha hb hT ↦ ?_
  · show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · have e : sampled sp = (challengeOf (ProverAsm.Statement.TranscriptTier.duplexed sp).state, ProverAsm.Statement.TranscriptTier.duplexed sp) := ProverAsm.Transcript.X64Tier.sampled_none P.tr.1
    rw [e] at cont
    exact cont st2 (ha.pc.trans hl1.2.2.2) (P1.after k2 ha hL (fun _ h ↦ h) (fun _ h ↦ P.mem h) P.sub hT) ⟨gf_wrap H (show o + 24 * 1 ≤ 3072 by omega), by simpa using hb⟩ ((FrSame.into (fun _ _ _ ↦ rfl) f1 (within_empty _)).into ha.frame (by simp [within]))
      (fun r hr ↦ (ha.regs r (List.all_eq_true.mp o7 r hr)).trans (rg (.tail _ (.tail _ hr)))) ha.reach

omit H hps [Host] in
/-- The blocks of the `ProverState`: the proof's, and those of the openings. -/
theorem ps_split {b : BitVec 64 × Nat} (hb : b ∈ ({ t.heap with proof := pv } : ProverAsm.Statement.TranscriptTier.PsHeap).blocks) : b ∈ pv.block 1 ∨ b ∈ openBlocks t.heap := by
  unfold ProverAsm.Statement.TranscriptTier.PsHeap.blocks at hb
  rw [List.append_assoc] at hb
  exact List.mem_append.mp hb

/-- The openings' blocks stay live. -/
theorem open_live (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) {own : List (BitVec 64 × Nat)} {m : MachineData} (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) : ∀ b ∈ openBlocks t.heap, b ∈ σ'.live := by
  intro b hb
  have hpos : 0 < b.2 := (H.rt.2.2.1.2.2 b (hop b hb)).2.2.2.2.1
  have h0 : InRange b.1 b.2 b.1 := by
    show (b.1 - b.1).toNat < b.2
    rw [BitVec.sub_self]
    exact hpos
  refine h.run.2.1 b (hop b hb) (fun hx ↦ ?_) fun hx ↦ ?_
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hx
    exact H.scr b.1 (line_region (List.mem_range.mp hi) (by rw [e]; exact h0)) ⟨b, List.mem_append_left _ (hps.opens b hb), h0⟩
  · have := H.apart b (hps.opens b hb) b hx
    unfold Apart at this
    omega

/-- **The transcript after a call** of a function that leaves it alone. -/
theorem tr_after (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) {own' kp : List (BitVec 64 × Nat)} {st1 st2 : MachineState} {l : Label} {L1 : List (Nat × Nat)} (hT : TranscriptIn σ' st1.data.dmem ps t sp bytes pv)
    (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ'' lines own' st2.data) (ha : After m0 rw s0 st1 l L1 kp st2) (h1 : ∀ b ∈ pv.block 1, b ∈ own' ∧ b ∈ kp) : TranscriptIn σ'' st2.data.dmem ps t sp bytes pv := by
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep hT (fun q ⟨r, hr, hq⟩ ↦ ?_) fun c hc ↦ ?_
  · rcases ps_blocks hps hr with hr | hr
    · exact ha.written q ⟨r, hr, hq⟩ id
    · exact ha.blocks r (h1 r hr).2 q hq
  · exact (ps_split hc).elim (fun hc ↦ hk.own.live c (h1 c hc).1) fun hc ↦ open_live H hps hop hk c hc

set_option maxHeartbeats 1000000 in
/-- **A buffer is freed, if it has a block.** What the walk wrote besides and its registers are in its leaf's state, at `st1`. -/
theorem Path.free_if (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {b : Frame.Buf} {z : Nat} (P : Path' L hold h0 lines (depth m0) l1 (b.block z ++ l2) σ' pv sp bytes st.data) {code : List Directive} (hpl : Placed code k)
    {i ret o : Nat} {xs : List (Reg64 × Sym)} {ws : List Write} {vs : List (BitVec 64)} {x : BitVec 64} {jt : List (Nat × Nat)} {cuts : List Nat} {S0 S1 : SState} {lim : List (Nat × Nat)}
    (hw : NativeRustcX64.Sym.run code jt cuts (freeCut i ret o xs ws).i (freeCut i ret o xs ws).S =
      some [⟨[(.cmp .eq .W64 (.var 20) (.lit 0), true)], S0, .at ret⟩, ⟨[(.cmp .eq .W64 (.var 20) (.lit 0), false)], S1, .call "free" ret⟩])
    (o0 : PathLeaf S0 8 lim L = true) (o1 : PathLeaf S1 0 lim L = true ∧ S1.reg .rdi = some (.var 21)) (hcap : Frame.FW m0 st.data o b.cap) (hptr : Frame.FW m0 st.data (o + 8) b.ptr.toNat)
    (hpc : st.pc = Host.addrOf (k + i))
    (hregs : ∀ p ∈ xs, reg st.data p.1 = p.2.eval ((freeCut i ret o xs ws).envAt k (ghosts m0 (gotAddr "free" :: x :: BitVec.ofNat 64 b.cap :: b.ptr :: vs)) st.data))
    (hwords : ∀ w ∈ ws, ByteWord st.data.dmem (((freeCut i ret o xs ws).envAt k (ghosts m0 (gotAddr "free" :: x :: BitVec.ofNat 64 b.cap :: b.ptr :: vs)) st.data).base w.r + BitVec.ofNat 64 w.off) w.n
      (w.v.eval ((freeCut i ret o xs ws).envAt k (ghosts m0 (gotAddr "free" :: x :: BitVec.ofNat 64 b.cap :: b.ptr :: vs)) st.data)))
    (h1 : ∀ b ∈ hold', b ∈ hold) (h2 : ∀ b ∈ hold', b ∈ l1 ++ l2) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (hs : Reaches s0 st)
    (cont : ∀ (st1 st2 : MachineState) (σ'' : RtState) (S2 : SState), S2 = S0 ∨ S2 = S1 → Match ((freeCut i ret o xs ws).envAt k (ghosts m0 (gotAddr "free" :: x :: BitVec.ofNat 64 b.cap :: b.ptr :: vs)) st.data) S2 st1.data → st2.pc = Host.addrOf (k + ret) →
      Path' L hold' h0 lines (depth m0) l1 l2 σ'' pv sp bytes st2.data → FrSame m0 lim st.data.dmem st2.data.dmem → FrSame m0 [] st1.data.dmem st2.data.dmem →
      OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st2.data.dmem → (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hN : b.cap < 2 ^ 64 := hcap.2 ▸ wordOf_lt_pow _ _ 8
  have hrs : (freeCut i ret o xs ws).regions (ghosts m0 (gotAddr "free" :: x :: BitVec.ofNat 64 b.cap :: b.ptr :: vs)) = frameReg m0 :: [(gotAddr "free", 8)] := rfl
  have keep : ∀ c ∈ l1 ++ pv.block 1 ++ l2, c ∈ l1 ++ pv.block 1 ++ (b.block z ++ l2) := fun c hc ↦ (List.mem_append.mp hc).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  have cap0 : ∀ {t : Bool}, CmpOp.eq.apply .W64 (BitVec.ofNat 64 b.cap) (BitVec.ofNat 64 0) = t → t = decide (b.cap = 0) := fun h ↦ (Begin.eq64 h).trans (by
    congr 1
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    rfl)
  refine P.run H hps hpl hw hrs (fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact got_seen H P.kept hsy) (List.pairwise_singleton _ _) hpc (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, rfl, trivial⟩ hs
    ⟨⟨8, lim, depth m0, o0, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, ⟨0, lim, depth m0 + 8, o1.1, by omega, fun st1 hl hs1 P1 f1 s1 ↦ ?_⟩, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact hregs p hp'
  · rcases List.mem_cons.mp hw' with rfl | hw'
    · rw [base_at (i := 0) hrs rfl, BitVec.add_zero]
      exact got_label P.kept hsy
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_in H hrs (.ofNat hcap)
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact frame_in H hrs (.of hptr rfl)
    · exact hwords w hw'
  · rw [List.mem_singleton.mp hp']
    exact base_at (i := 0) hrs rfl
  · have hb : b.block z = [] := by rw [Frame.Buf.block, ite_eq_left (of_decide_eq_true (cap0 hl.2.1.1).symm)]
    have k1 := P1.kept
    rw [hb, List.nil_append] at k1
    exact cont st1 st1 σ' S0 (.inl rfl) hl.1 hl.2.2 ⟨k1, P1.rbp, P1.r13, P1.frame, h2, P1.own.sub h1, P1.tr⟩ f1 (fun _ _ _ ↦ rfl) (fun c hc q hq ↦ s1 q (P.kept.own_stk H (keep c hc) hq)) (fun _ _ ↦ rfl) hs1
  · have hb : b.block z = [(b.ptr, z * b.cap)] := by rw [Frame.Buf.block, ite_eq_right (of_decide_eq_false (cap0 hl.2.1.1).symm)]
    have hperm : (l1 ++ pv.block 1 ++ (b.block z ++ l2)).Perm ((b.ptr, z * b.cap) :: (l1 ++ pv.block 1 ++ l2)) := by rw [hb]; exact List.perm_middle
    have hnd := List.nodup_cons.mp (hperm.nodup_iff.mp (own_nodup P1.kept))
    refine free_step H hfree hSr P1.kept (b := (b.ptr, z * b.cap)) (hperm.mem_iff.mpr List.mem_cons_self) hl.2.2.1 (tmpl_reg hl o1.2) hs1 fun st2 σ'' k2 ha ↦ ?_
    have hsub : ∀ c ∈ l1 ++ pv.block 1 ++ l2, c ∈ (l1 ++ pv.block 1 ++ (b.block z ++ l2)).filter (· ∉ [(b.ptr, z * b.cap)]) := fun c hc ↦
      List.mem_filter.mpr ⟨keep c hc, decide_eq_true fun hx ↦ hnd.1 (List.mem_singleton.mp hx ▸ hc)⟩
    have k3 := k2.sub hsub hnd.2
    have mid : ∀ c ∈ l1 ++ l2, c ∈ l1 ++ pv.block 1 ++ l2 := fun c hc ↦ (List.mem_append.mp hc).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
    have hT : TranscriptIn σ'' st2.data.dmem ps t sp bytes pv := by
      refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep P1.tr (fun q ⟨r, hr, hq⟩ ↦ ?_) fun c hc ↦ ?_
      · rcases ps_blocks hps hr with hr | hr
        · exact ha.written q ⟨r, hr, hq⟩ id
        · exact ha.blocks r (hsub r (List.mem_append_left _ (List.mem_append_right _ hr))) q hq
      · refine (ps_split hc).elim (fun hc ↦ k3.own.live c (List.mem_append_left _ (List.mem_append_right _ hc))) fun hc ↦ open_live H hps hop k3 c hc
    exact cont st1 st2 σ'' S1 (.inr rfl) hl.1 (ha.pc.trans hl.2.2.2) (P1.after k3 ha rfl h1 (fun c hc ↦ hsub c (mid c (h2 c hc))) h2 hT) (f1.into ha.frame rfl) ha.frame
      (fun c hc q hq ↦ (ha.blocks c (hsub c hc) q hq).trans (s1 q (P.kept.own_stk H (keep c hc) hq))) ha.regs ha.reach

/-- **The call of `free`** for the first block of `l2`. -/
theorem Path.free_call (hfree : FreeSpec rt Sr) (hSr : Sr + 3184 ≤ S) {c : BitVec 64 × Nat} (P : Path' L hold h0 lines (depth m0 + 8) l1 (c :: l2) σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! "free")
    (hdi : reg st.data .rdi = c.1) (h1 : ∀ b ∈ hold', b ∈ hold) (h2 : ∀ b ∈ hold', b ∈ l1 ++ l2) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (hs : Reaches s0 st)
    (cont : ∀ (st2 : MachineState) (σ'' : RtState), st2.pc = retOf st.data → Path' L hold' h0 lines (depth m0) l1 l2 σ'' pv sp bytes st2.data → FrSame m0 [] st.data.dmem st2.data.dmem →
      OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st2.data.dmem → (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hperm : (l1 ++ pv.block 1 ++ (c :: l2)).Perm (c :: (l1 ++ pv.block 1 ++ l2)) := List.perm_middle
  have hnd := List.nodup_cons.mp (hperm.nodup_iff.mp (own_nodup P.kept))
  refine free_step H hfree hSr P.kept (b := c) (hperm.mem_iff.mpr List.mem_cons_self) hpc hdi hs fun st2 σ'' k2 ha ↦ ?_
  have hsub : ∀ x ∈ l1 ++ pv.block 1 ++ l2, x ∈ (l1 ++ pv.block 1 ++ (c :: l2)).filter (· ∉ [c]) := fun x hx ↦
    List.mem_filter.mpr ⟨hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx), decide_eq_true fun hx' ↦ hnd.1 (List.mem_singleton.mp hx' ▸ hx)⟩
  have k3 := k2.sub hsub hnd.2
  have mid : ∀ x ∈ l1 ++ l2, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have pin : ∀ x ∈ pv.block 1, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)
  exact cont st2 σ'' ha.pc (P.after k3 ha rfl h1 (fun x hx ↦ hsub x (mid x (h2 x hx))) h2 (tr_after H hps hop P.tr k3 ha fun x hx ↦ ⟨pin x hx, hsub x (pin x hx)⟩)) ha.frame (ha.blocks.sub hsub) ha.regs ha.reach

omit H hps in
/-- The blocks in another order. -/
theorem Path.perm {m : MachineData} (P : Path' L hold h0 lines f l1 l2 σ' pv sp bytes m) (h : l2'.Perm l2) : Path' L hold h0 lines f l1 l2' σ' pv sp bytes m :=
  ⟨P.kept.perm (h.append_left _), P.rbp, P.r13, P.frame, fun b hb ↦ (List.mem_append.mp (P.sub b hb)).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (h.mem_iff.mpr hb), P.own, P.tr⟩

/-- **A scalar is sent** by the call at the leaf of a walk. -/
theorem Path.send {Sx o : Nat} {x : E} (hadd : AddScalarAbort rt Sx) (hSx : addScalarStack Sx + 3184 ≤ S) (Rc : RoAt S σ T pool wp tb cell sc blocks rw m0 [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize)])
    (hrc : RcAt m0.dmem) (P : Path' L hold h0 lines (depth m0 + 8) l1 l2 σ' pv sp bytes st.data) (hpc : st.pc = Kraken.label! addScalarSym) (hdi : reg st.data .rdi = ps) (hsi : reg st.data .rsi = gf m0 o)
    (ho : o + 24 ≤ 3072) (hx : BytesAt st.data.dmem (gf m0 o) x.toBytes) (hlen : (t.proof ++ bytes).length < 2 ^ 61) (hs : Reaches s0 st) (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st2 σ'' pv', st2.pc = retOf st.data → Path' L hold h0 lines (depth m0) l1 l2 σ'' pv' (observed sp x) (bytes ++ x.toBytes) st2.data → FrSame m0 [] st.data.dmem st2.data.dmem →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st :=
  add_scalar_step H hadd hSx Rc hrc hps P.kept hpc hdi hsi ho hx hlen P.tr hs (fun st' h1 h2 ↦ stop st' (refused_sub (.tail _ (.head _)) hs hpc h1 h2)) fun st2 σ'' pv' k2 ha hT ↦
    cont st2 σ'' pv' ha.pc (P.after k2 ha rfl (fun _ h ↦ h) P.sub P.sub hT) ha.frame ha.regs ha.reach

end

end

end

#guard_axioms Path.draw
#guard_axioms Path.send
#guard_axioms Path.free_if

end ProverAsm.Bus.X64.Products.Kit
