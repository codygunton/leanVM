module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Vec
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Keep
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutRow
public import ProverAsm.Model.KeccakGkr.Layer.Product
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.SlotInit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Vec
import ProverAsm.Model.KeccakGkr.Open.Blocks
import ProverAsm.Model.End.Layer
import ProverAsm.Model.KeccakGkr.Stage.Follows
import ProverAsm.Heavy

/-!
# `prove_layer` evaluates the product polynomial at the point (x86-64)

`value_run`: from the return of `mu_at` (`PointCut`, 1282) to the call of `calloc` before 1417 (`ValueCut`). The instance weights go to their slots, the claim's value is the product polynomial at `s` (the loop at
1358, `HL.loop`), and the operands of a product by `s` go to the frame.

- `Rows.LayerEntry.masks`: the witness that the row names holds the specification's masks;
- `value_point`: the product polynomial at `s` is the value of the specification's state.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Statement.Transcript (sampled)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerView layerAt layerSent packLog packLog_spec steps_le stageWitness)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind add_add_ofNat)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- The loop at 1358. -/
def L1 : HL where
  i := 1358
  j := 1379
  e := 1403
  acc := .mm0
  hi := .rcx
  s0 := .mm7
  s1 := .mm8
  s2 := .mm9
  tab := .mm6
  bs := .rsp
  ix := .rax
  off := -3776
  z := 0
  mid := [(.mm0, [.var 200, .var 201]), (.mm1, [.var 202, .var 203]), (.mm3, [.var 204, .var 205])]
  xv := []
  xr := [.rbp, .rbx, .r8, .r12, .r13, .r14, .r15]

/-- The places of weight `i`'s three words, and where `mu_at` left them. -/
def muWords : List (Nat × Nat × Sym) :=
  (List.range 12).flatMap (fun i ↦ [(0, (muSlots.getD i (0, 0)).1 + 16, .load 0 (11472 + 24 * i) 8), (0, (muSlots.getD i (0, 0)).1 + 24, .load 0 (11480 + 24 * i) 8), (0, (muSlots.getD i (0, 0)).2 + 16, .load 0 (11488 + 24 * i) 8)]) ++
    ((List.range 4).flatMap (fun i ↦ [(0, muLast.getD i 0 + 16, .load 0 (11760 + 24 * i) 8), (0, muLast.getD i 0 + 24, .load 0 (11768 + 24 * i) 8)]) ++ [(0, 480, .load 0 11824 8), (0, 1016, .load 0 11848 8)])

/-- At the loop: the weights are in their slots, the vector registers as the loop reads them. -/
def toLoop : To where
  stop := .at 1358
  regs := [(.rax, .lit 1128), (.rcx, .lit 0), (.r8, .reg .r12), (.r13, .load 0 11776 8), (.r12, .load 0 11800 8), (.r14, .reg .r14), (.r15, .reg .r15), (.rbx, .reg .rbx)]
  words := muWords
  fr := muWords.map fun w ↦ (w.2.1, w.2.1 + 8)
  more S := decide (S.vreg .mm0 = some [.lit 0, .lit 0]) && decide (S.vreg .mm6 = some tabS) && decide (S.vreg .mm7 = some [.load 0 48 8, .load 0 56 8]) &&
    decide (S.vreg .mm8 = some [.reg .rbx, .bin .xor .W64 (.reg .r12) (.reg .r15)]) && decide (S.vreg .mm9 = some [.bin .xor .W64 (.reg .rbx) (.load 0 48 8), .bin .xor .W64 (.reg .rbx) (.load 0 56 8)])

/-- At `calloc`: the value and the operands of a product by `s` are in the frame. -/
def toCalloc : To where
  stop := .call "calloc" 1417
  rsp := 8
  regs := [(.rdi, .lit 9216), (.rsi, .lit 1), (.r15, .lit 1), (.r14, .reg .r14), (.r13, .reg .r13), (.r12, .reg .r12)]
  words := [(0, 176, .vreg .mm9 0), (0, 184, .vreg .mm9 1), (0, 80, .vreg .mm8 0), (0, 88, .vreg .mm8 1), (0, 1904, .vreg .mm0 0), (0, 1912, .vreg .mm0 1), (0, 1920, .reg .rcx), (0, 1432, .reg .r15), (0, 1440, .reg .r8),
    (0, 1008, .reg .rbx), (0, 3024, .reg .r15), (0, 3032, .reg .r8), (0, 3040, .reg .rbx)]
  fr := [(176, 192), (80, 96), (1904, 1928), (1432, 1448), (1008, 1016), (3024, 3048)]

abbrev al1282 : List Nat := [32, 192, 256, 512, 736, 480, 704, 816, 1040, 1664, 1648, 1840, 832, 432, 240, 416, 800, 11456, 11504, 11552, 11600, 11648, 11696, 11744, 11792]
abbrev s1282 : SState := tS "calloc" [] al1282 []
abbrev s1403 : SState := tS "calloc" [] [64, 160, 1888] [.mm0, .mm8, .mm9]

end

public section

sym_walk k1282 := run code jumpTargets [1358] 1282 s1282
sym_walk k1403 := run code jumpTargets [] 1403 s1403

theorem w1282 : ∃ lv, run code jumpTargets [1358] 1282 s1282 = some lv ∧ lv.all (fun lf ↦ [toLoop].any (·.ok lf)) = true := ⟨_, k1282, by heavy_decide⟩
theorem w1403 : ∃ lv, run code jumpTargets [] 1403 s1403 = some lv ∧ lv.all (fun lf ↦ [toCalloc].any (·.ok lf)) = true := ⟨_, k1403, by heavy_decide⟩

sym_walk k1358 := run code jumpTargets [1379] L1.head.i L1.head.S
sym_walk k1379 := run code jumpTargets [1358, 1403] L1.midC.i L1.midC.S

/-- The two leaves of a pass, both in the state `S`. -/
@[expose] def HL.two (L : HL) (S : SState) : List Leaf := [⟨[(.not (.cmp .eq .W64 HL.ixS (.lit L.z)), true)], S, .at L.i⟩, ⟨[(.not (.cmp .eq .W64 HL.ixS (.lit L.z)), false)], S, .at L.e⟩]

/-- The checks of the loop at 1358. -/
theorem L1_ok [Kraken.Labels] : L1.Ok code jumpTargets := by
  have h : ((stepTab (fun i ↦ [(0, .v i)]) [] (mkσ L1.midC k1358.S0) HL.gs []).any fun e ↦ roStage [] HL.gs L1.xr L1.head L1.midC k1358.S0 [] e && (L1.two k1379.S0).all (L1.leafOk e)) = true := by heavy_decide
  generalize stepTab _ _ _ _ _ = o at h
  cases o with
  | none => cases h
  | some e => exact ⟨_, L1.two k1379.S0, e, k1358, (Bool.and_eq_true_iff.mp h).1, k1379, (Bool.and_eq_true_iff.mp h).2⟩

/-! ## The value at the point -/

/-- **The witness that the row names holds the specification's masks.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Rows.LayerEntry.masks [Kraken.Labels] {rt : Runtime} {S off d : Nat} {tb cell : BitVec 64} {a : LayerArgs} {m0 : MachineData} (h : Rows.LayerEntry rt S tb cell off a d m0) :
    5 ≤ packLog a.steps ∧ ProverAsm.Model.KeccakGkr.Layer.BlocksHold (layerView a.witness) d (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)) := by
  obtain ⟨inputs, hsize, hw⟩ := h.column
  obtain ⟨hP, hn⟩ := packLog_spec a.steps
  have hsh : ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape a.steps) = ⟨packLog a.steps + 4, 12⟩ := by
    show (⟨(ProverAsm.Model.Orch.shape a.steps).nLog, 12⟩ : ProverAsm.Model.KeccakGkr.Witness.Shape) = _
    rw [hn]
  have hle : inputs.size ≤ 2 ^ (packLog a.steps + 4) := by rw [hsize, ← hn]; exact steps_le a.steps
  have hb := ProverAsm.Model.KeccakGkr.Witness.blocksHold_fromCommitted hP hle (ProverAsm.Model.KeccakGkr.Witness.colOf_of_writtenBy hP hw) a.fresh (step := d) h.step.2
  rw [ProverAsm.Model.KeccakGkr.Witness.ofLane_colBuf, hsize] at hb
  refine ⟨hP, ?_⟩
  unfold LayerArgs.witness stageWitness layerView
  rw [hsh]
  exact hb

/-- **The product polynomial's value at the point is the specification's.** -/
theorem value_point {a : LayerArgs} {d : Nat} {sp : Sponge} {pf : List UInt8} {x : LayerState} (hlen : a.claim.point.length = packLog a.steps + 1)
    (hb : 5 ≤ packLog a.steps ∧ ProverAsm.Model.KeccakGkr.Layer.BlocksHold (layerView a.witness) d (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)))
    (h : drive (a.at_ d 0) a.sponge a.proof = some (x, sp, pf)) :
    (ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim (perPackOf a d)).length = 47 ∧
      LeanVM.Protocol.Verifier.polyEval (ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim (perPackOf a d)) x.s = x.value a.claim := by
  have e : ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim (perPackOf a d) = gCoeffs (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)) a.claim.point a.claim.weights :=
    ProverAsm.Model.KeccakGkr.Layer.productCoeffs_eq hb.1 hb.2 a.claim hlen
  rw [e]
  refine ⟨ProverAsm.Model.KeccakGkr.Stage.length_gCoeffs .., ?_⟩
  have h : drive (layerAt a.word (packLog a.steps) d a.claim 0) a.sponge a.proof = some (x, sp, pf) := h
  unfold layerAt at h
  rw [drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact (ProverAsm.Model.KeccakGkr.Stage.value_start hlen _).symm

/-! ## The piece -/

theorem XmmAt.cast {d : MachineData} {r : RegMm} {a b a' b' : BitVec 64} (h : XmmAt d r a b) (ha : a = a') (hb : b = b') : XmmAt d r a' b' := ha ▸ hb ▸ h

theorem muWords_mem : (∀ i < 12, (0, (muSlots.getD i (0, 0)).1 + 16, Sym.load 0 (11472 + 24 * i) 8) ∈ muWords ∧ (0, (muSlots.getD i (0, 0)).1 + 24, Sym.load 0 (11480 + 24 * i) 8) ∈ muWords ∧
      (0, (muSlots.getD i (0, 0)).2 + 16, Sym.load 0 (11488 + 24 * i) 8) ∈ muWords) ∧
    (∀ i < 4, (0, muLast.getD i 0 + 16, Sym.load 0 (11760 + 24 * i) 8) ∈ muWords ∧ (0, muLast.getD i 0 + 24, Sym.load 0 (11768 + 24 * i) 8) ∈ muWords) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h : ∀ w ∈ [(0, (muSlots.getD i (0, 0)).1 + 16, Sym.load 0 (11472 + 24 * i) 8), (0, (muSlots.getD i (0, 0)).1 + 24, .load 0 (11480 + 24 * i) 8), (0, (muSlots.getD i (0, 0)).2 + 16, .load 0 (11488 + 24 * i) 8)], w ∈ muWords :=
      fun w hw ↦ List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hw⟩)
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · have h : ∀ w ∈ [(0, muLast.getD i 0 + 16, Sym.load 0 (11760 + 24 * i) 8), (0, muLast.getD i 0 + 24, .load 0 (11768 + 24 * i) 8)], w ∈ muWords :=
      fun w hw ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hw⟩))
    exact ⟨h _ (by simp), h _ (by simp)⟩

/-- The high limbs of the last two weights. -/
theorem muWords_hi : (0, 480, Sym.load 0 11824 8) ∈ muWords ∧ (0, 1016, Sym.load 0 11848 8) ∈ muWords :=
  ⟨List.mem_append_right _ (List.mem_append_right _ (by simp)), List.mem_append_right _ (List.mem_append_right _ (by simp))⟩

/-- The ranges of the slots. -/
@[expose] def muR : List (Nat × Nat) := [(464, 472), (1000, 1008)] ++ muSlots.flatMap (fun p ↦ [(p.1, p.1 + 16), (p.2, p.2 + 8)]) ++ muLast.map fun o ↦ (o, o + 16)

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i j : Nat} {st st' : MachineState} {R : List (Nat × Nat)} {L : List Region}
  {ms : DataMem}

/-- **A place after code that writes nothing.** -/
theorem Pl.sameMem (he : LEntry c) (h : Pl k c lines bl sp' pf' pv σc i R L ms st) (hm : st'.data.dmem = st.data.dmem) (hr : reg st'.data .rsp = reg st.data .rsp) (hb : reg st'.data .rbp = reg st.data .rbp)
    (hdf : st'.data.df = st.data.df) (hpc : st'.pc = Host.addrOf (k + j)) : Pl k c lines bl sp' pf' pv σc j R L ms st' :=
  ⟨⟨⟨hr.trans h.rsp, hb.trans h.rbp, hdf.trans h.df, by rw [hm]; exact h.saved, h.run.write he (by rw [hm]; exact fun _ h ↦ h) (Wk := fun _ ↦ False) (fun _ _ ↦ by rw [hm]) fun _ h ↦ h.elim⟩, hpc⟩, by rw [hm]; exact h.fr,
    by rw [hm]; exact h.hp⟩

end

section
variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {k : Nat} {st : MachineState}

/-- The ranges of the frame that the piece keeps. -/
abbrev keptV : List (Nat × Nat) := (640, 648) :: (32, 48) :: (3800, 4928) :: commonR

/-- **The value at the point** (1282 to the call of `calloc` before 1417). Conditions not shown together: no example state yet. -/
theorem value_run (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (hlen : a.claim.point.length = packLog a.steps + 1)
    (hb : 5 ≤ packLog a.steps ∧ ProverAsm.Model.KeccakGkr.Layer.BlocksHold (layerView a.witness) d (packLog a.steps) (layerMasks a.word (packLog a.steps) (11 - d)))
    (hpc : st.pc = Host.addrOf (k + 1282)) (H : PointCut rt S a d m0 lines P x sp pf pv σc st.data) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Kraken.label! "calloc" → retOf st'.data = Host.addrOf (k + 1417) → ValueCut rt S a d m0 lines P x sp pf pv σc st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hlf : ∀ o, lf m0 o = (a.call rt S m0).l + BitVec.ofNat 64 (o + 16) := lf_eq (a.call rt S m0)
  obtain ⟨hl47, hval⟩ := value_point hlen hb H.drive
  generalize hc : a.call rt S m0 = c at *
  have hcm : c.m0 = m0 := by rw [← hc]; rfl
  have P0 : Pl k c lines P.blocks sp pf pv σc 1282 keptV P.blocks st.data.dmem st :=
    ⟨⟨⟨by rw [H.rsp, hlf], by rw [hcm]; exact H.rbp, H.df, by rw [hcm]; exact H.saved, hc ▸ H.run⟩, hpc⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hL : P.blocks ⊆ P.blocks := List.Subset.refl _
  have hfs : ("calloc" : Label) ∈ runtimeSyms := by decide
  -- the weights go to their slots
  have mu : ∀ i < 16, WordAt st.data.dmem (c.l + BitVec.ofNat 64 (11472 + 24 * i)) 8 (toF (muOf x.s i)).c0.toNat ∧ WordAt st.data.dmem (c.l + BitVec.ofNat 64 (11480 + 24 * i)) 8 (toF (muOf x.s i)).c1.toNat ∧
      WordAt st.data.dmem (c.l + BitVec.ofNat 64 (11488 + 24 * i)) 8 (toF (muOf x.s i)).c2.toNat := fun i hi ↦ by
    have h := H.mu i hi
    rw [hlf, add_add_ofNat] at h
    have h := elem_frame.mp h
    rwa [show 11456 + 16 + 24 * i + 8 = 11480 + 24 * i by omega, show 11456 + 16 + 24 * i + 16 = 11488 + 24 * i by omega] at h
  have l0 : WordAt st.data.dmem (c.l + BitVec.ofNat 64 48) 8 (toF x.s).c0.toNat := by have := H.sLow.1; rwa [hlf] at this
  have l1 : WordAt st.data.dmem (c.l + BitVec.ofNat 64 56) 8 (toF x.s).c1.toNat := by
    have := H.sLow.2
    rwa [show lf m0 32 + 8#64 = lf m0 40 from lf_add m0 32 8, hlf] at this
  refine P0.toAtL.walk hp he (P0.run.tRegs he P0.rsp P0.df hfs) (ret := (Host.addrOf (k + 1358)).toBitVec)
    (P0.run.tMatch he P0.rsp P0.df hfs (by decide) (fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ absurd h List.not_mem_nil) (T := toLoop) rfl w1282 trivial fun s1 W1 ↦ ?_
  have P1 : Pl k c lines P.blocks sp pf pv σc 1358 keptV P.blocks st.data.dmem s1 :=
    P0.step he (W1.at he P0.toAtL (fun q h ↦ (noHeap rfl h).elim) (.inl rfl) rfl) W1.lst (by decide) hL fun q _ ↦ ⟨id, fun h ↦ noHeap rfl h⟩
  have mw := muWords_mem
  have slots : ∀ i < 12, SplitAt s1.data.dmem (lf m0 (muSlots.getD i (0, 0)).1) (lf m0 (muSlots.getD i (0, 0)).2) (muOf x.s i) := fun i hi ↦ by
    obtain ⟨m1, m2, m3⟩ := mu i (by omega)
    obtain ⟨n1, n2, n3⟩ := mw.1 i hi
    refine ⟨by rw [hlf]; exact W1.fw n1 (ev_load0 m1), ?_, by rw [hlf]; exact W1.fw n3 (ev_load0 m3)⟩
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, lf_add, hlf]
    exact W1.fw n2 (ev_load0 m2)
  have lasts : ∀ i < 4, LowAt s1.data.dmem (lf m0 (muLast.getD i 0)) (muOf x.s (12 + i)) := fun i hi ↦ by
    obtain ⟨m1, m2, -⟩ := mu (12 + i) (by omega)
    obtain ⟨n1, n2⟩ := mw.2 i hi
    rw [show 11472 + 24 * (12 + i) = 11760 + 24 * i by omega] at m1
    rw [show 11480 + 24 * (12 + i) = 11768 + 24 * i by omega] at m2
    refine ⟨by rw [hlf]; exact W1.fw n1 (ev_load0 m1), ?_⟩
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, lf_add, hlf]
    exact W1.fw n2 (ev_load0 m2)
  have h464 : WordAt s1.data.dmem (lf m0 464) 8 (toF (muOf x.s 14)).c2.toNat := by rw [hlf]; exact W1.fw (o := 480) muWords_hi.1 (ev_load0 (mu 14 (by decide)).2.2)
  have h1000 : WordAt s1.data.dmem (lf m0 1000) 8 (toF (muOf x.s 15)).c2.toNat := by rw [hlf]; exact W1.fw (o := 1016) muWords_hi.2 (ev_load0 (mu 15 (by decide)).2.2)
  have r13 : reg s1.data .r13 = (toF (muOf x.s 12)).c2 := (W1.regs (.r13, .load 0 11776 8) (by simp [toLoop])).trans (ev_load0 (mu 12 (by decide)).2.2)
  have r12 : reg s1.data .r12 = (toF (muOf x.s 13)).c2 := (W1.regs (.r12, .load 0 11800 8) (by simp [toLoop])).trans (ev_load0 (mu 13 (by decide)).2.2)
  have r8 : reg s1.data .r8 = (toF x.s).c1 := (W1.regs (.r8, .reg .r12) (by simp [toLoop])).trans H.sRegs.2.1
  have r15 : reg s1.data .r15 = (toF x.s).c0 := (W1.regs (.r15, .reg .r15) (by simp [toLoop])).trans H.sRegs.1
  have rbx : reg s1.data .rbx = (toF x.s).c2 := (W1.regs (.rbx, .reg .rbx) (by simp [toLoop])).trans H.sRegs.2.2
  have r14 : reg s1.data .r14 = P.packW := (W1.regs (.r14, .reg .r14) (by simp [toLoop])).trans H.r14
  have rax : reg s1.data .rax = BitVec.ofNat 64 (L1.z + 24 * (46 + 1)) := W1.regs (.rax, .lit 1128) (by simp [toLoop])
  have rcx : reg s1.data .rcx = 0#64 := W1.regs (.rcx, .lit 0) (by simp [toLoop])
  obtain ⟨S1, hm1, hv1⟩ := W1.raw
  simp only [toLoop, Bool.and_eq_true, decide_eq_true_eq] at hv1
  obtain ⟨⟨⟨⟨v0, v6⟩, v7⟩, v8⟩, v9⟩ := hv1
  have X0 := vecOk_xmm (hm1.vregs _ _ v0)
  have X6 := vecOk_xmm (hm1.vregs _ _ v6)
  have X7 := vecOk_xmm (hm1.vregs _ _ v7)
  have X8 := vecOk_xmm (hm1.vregs _ _ v8)
  have X9 := vecOk_xmm (hm1.vregs _ _ v9)
  rw [ev_load0 l0, ev_load0 l1] at X7
  have X8' : XmmAt s1.data .mm8 (toF x.s).c2 ((toF x.s).c0 ^^^ (toF x.s).c1) :=
    X8.cast H.sRegs.2.2 ((ev_xorS ..).trans ((congrArg₂ (· ^^^ ·) H.sRegs.2.1 H.sRegs.1).trans (BitVec.xor_comm ..)))
  have X9' : XmmAt s1.data .mm9 ((toF x.s).c0 ^^^ (toF x.s).c2) ((toF x.s).c1 ^^^ (toF x.s).c2) :=
    X9.cast ((ev_xorS ..).trans ((congrArg₂ (· ^^^ ·) H.sRegs.2.2 (ev_load0 l0)).trans (BitVec.xor_comm ..))) ((ev_xorS ..).trans ((congrArg₂ (· ^^^ ·) H.sRegs.2.2 (ev_load0 l1)).trans (BitVec.xor_comm ..)))
  -- the loop
  have coeffs : ElemsAt s1.data.dmem (c.l + BitVec.ofNat 64 3816) (ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim (perPackOf a d)).length
      fun i ↦ (ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim (perPackOf a d)).getD i 0 := by
    have := elemsFrame (R := keptV) (by have := P1.fr; rwa [hcm] at this) (by decide) H.product
    rwa [hl47, show c.l + BitVec.ofNat 64 3816 = lf m0 3800 from (hlf 3800).symm]
  have hnw : NoWrap (c.l + BitVec.ofNat 64 3816) (24 * (ProverAsm.Model.KeccakGkr.Layer.productCoeffs a.claim (perPackOf a d)).length) := by
    rw [hl47]
    have h1 : c.dc.base.toNat + 74480 ≤ 2 ^ 64 := he.frameOk.1.frame_nw
    have h2 : (c.dc.base + BitVec.ofNat 64 3816).toNat = c.dc.base.toNat + 3816 := he.frameOk.1.base_add (show 3816 < 74480 by decide)
    have h3 : c.dc.base = c.l := rfl
    rw [h3] at h1 h2
    unfold NoWrap
    omega
  refine HL.loop (v := fun _ ↦ 0) (b := c.l + 16#64) hp L1_ok (Nat.zero_le _) (by omega) (by rw [hl47]; decide) hnw ?_ 46 (by omega) coeffs P1.pc P1.rsp rax ?_ ⟨X7, X8', X9', X6⟩
    (fun _ h ↦ absurd h List.not_mem_nil) fun s2 pc2 b2 a2 f2 _ m2 d2 k2 ↦ ?_
  · show c.l + 16#64 + BitVec.ofNat 64 (0 + 24) = c.l + BitVec.ofNat 64 3816 + BitVec.ofInt 64 (-3776)
    rw [show BitVec.ofInt 64 (-3776) = -3776#64 from rfl]
    bv_omega
  · rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨X0, rcx⟩
  rw [hval] at a2
  have P2 := P1.sameMem he m2 (b2.trans P1.rsp.symm) (k2 .rbp (by simp [L1])) d2 (j := 1403) pc2
  -- the value and the operands go to the frame
  refine P2.toAtL.walk hp he (P2.run.tRegs he P2.rsp P2.df hfs) (ret := (Host.addrOf (k + 1417)).toBitVec)
    (P2.run.tMatch he P2.rsp P2.df hfs (by decide) (fun _ h ↦ absurd h List.not_mem_nil) fun r hr ↦ ?_) (T := toCalloc) rfl w1403 rfl fun s3 W3 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, _, a2.1⟩
    · exact ⟨_, _, f2.v1⟩
    · exact ⟨_, _, f2.v2⟩
  have C3 := P2.toCall he (W3.call he P2.toAtL (fun q h ↦ (noHeap rfl h).elim) rfl rfl) W3.lst (by decide) hL fun q _ ↦ ⟨id, fun h ↦ noHeap rfl h⟩
  have F0 : XmmAt s2.data .mm0 (toF (x.value a.claim)).c0 (toF (x.value a.claim)).c1 := a2.1
  have F1 : XmmAt s2.data .mm8 (toF x.s).c2 ((toF x.s).c0 ^^^ (toF x.s).c1) := f2.v1
  have F2 : XmmAt s2.data .mm9 ((toF x.s).c0 ^^^ (toF x.s).c2) ((toF x.s).c1 ^^^ (toF x.s).c2) := f2.v2
  have e0 := fun j hj ↦ ev_vreg (env := tE c "calloc" s2.data (Host.addrOf (k + 1417)).toBitVec) (j := j) rfl F0 hj
  have e8 := fun j hj ↦ ev_vreg (env := tE c "calloc" s2.data (Host.addrOf (k + 1417)).toBitVec) (j := j) rfl F1 hj
  have e9 := fun j hj ↦ ev_vreg (env := tE c "calloc" s2.data (Host.addrOf (k + 1417)).toBitVec) (j := j) rfl F2 hj
  have q15 : reg s2.data .r15 = (toF x.s).c0 := (k2 .r15 (by simp [L1])).trans r15
  have q8 : reg s2.data .r8 = (toF x.s).c1 := (k2 .r8 (by simp [L1])).trans r8
  have qb : reg s2.data .rbx = (toF x.s).c2 := (k2 .rbx (by simp [L1])).trans rbx
  have w3 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toCalloc.words → v.eval (tE c "calloc" s2.data (Host.addrOf (k + 1417)).toBitVec) = y → WordAt s3.data.dmem (lf m0 o) 8 y.toNat := fun h hy ↦ by
    rw [hlf]; exact W3.fw h hy
  have w3' : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 8 + 16, v) ∈ toCalloc.words → v.eval (tE c "calloc" s2.data (Host.addrOf (k + 1417)).toBitVec) = y → WordAt s3.data.dmem (lf m0 o + 8#64) 8 y.toNat := fun {o} _ _ h hy ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, lf_add]; exact w3 h hy
  have hfr : Same (FrB m0 keptV) st.data.dmem s3.data.dmem := by have := C3.fr; rwa [hcm] at this
  have hmu : Same (FrB m0 muR) s1.data.dmem s3.data.dmem := by rw [← m2]; exact LSt.sameFr hcm W3.lst (by decide +kernel)
  refine cont s3 C3.pc C3.ret
    { run := hc ▸ C3.run, rbp := by rw [← hcm]; exact C3.rbp, df := C3.df, saved := by rw [← hcm]; exact C3.saved
      words0 := H.words0.congr (hfr.mono fun _ h ↦ h.sub (by decide)), words1 := H.words1.congr (hfr.mono fun _ h ↦ h.sub (by decide))
      words2 := Words2.congr H.words2 (hfr.mono fun _ h ↦ h.sub (by decide)) C3.hp
      ground := H.ground, drive := H.drive
      rsp := by rw [C3.rsp, hlf]; show c.l + 8#64 = c.l + 16#64 - 8#64; bv_omega
      args := ⟨W3.regs (.rdi, .lit 9216) (by simp [toCalloc]), W3.regs (.rsi, .lit 1) (by simp [toCalloc])⟩
      r14 := (W3.regs (.r14, .reg .r14) (by simp [toCalloc])).trans ((k2 .r14 (by simp [L1])).trans r14)
      r15 := W3.regs (.r15, .lit 1) (by simp [toCalloc])
      point := ⟨⟨fwSame hfr (by decide) H.sLow.1, wordSame8 hfr (by decide) H.sLow.2, w3 (o := 64) (by simp [toCalloc]) (e8 0 (by decide)), w3' (o := 64) (by simp [toCalloc]) (e8 1 (by decide)),
          w3 (o := 160) (by simp [toCalloc]) (e9 0 (by decide)), w3' (o := 160) (by simp [toCalloc]) (e9 1 (by decide))⟩,
        ⟨w3 (o := 1416) (v := .reg .r15) (by simp [toCalloc]) q15, w3' (o := 1416) (v := .reg .r8) (by simp [toCalloc]) q8, w3 (o := 992) (v := .reg .rbx) (by simp [toCalloc]) qb⟩,
        elem_words.mpr ⟨w3 (o := 3008) (v := .reg .r15) (by simp [toCalloc]) q15, w3' (o := 3008) (v := .reg .r8) (by simp [toCalloc]) q8, by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, lf_add]; exact w3 (o := 3024) (v := .reg .rbx) (by simp [toCalloc]) qb⟩⟩
      limit := fwSame hfr (by decide) H.limit
      value := elem_words.mpr ⟨w3 (o := 1888) (by simp [toCalloc]) (e0 0 (by decide)), w3' (o := 1888) (by simp [toCalloc]) (e0 1 (by decide)), by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, lf_add]; exact w3 (o := 1904) (v := .reg .rcx) (by simp [toCalloc]) a2.2⟩
      mu := fun i hi ↦ by
        have hin : inR muR (muSlots.getD i (0, 0)).1 8 = true ∧ inR muR ((muSlots.getD i (0, 0)).1 + 8) 8 = true ∧ inR muR (muSlots.getD i (0, 0)).2 8 = true := by revert i; decide +kernel
        exact (slots i hi).congr hmu hin.1 hin.2.1 hin.2.2
      muLow := fun i hi ↦ by
        have hin : inR muR (muLast.getD i 0) 8 = true ∧ inR muR (muLast.getD i 0 + 8) 8 = true := by revert i; decide +kernel
        exact (lasts i hi).congr hmu hin.1 hin.2
      muHigh := ⟨(W3.regs (.r13, .reg .r13) (by simp [toCalloc])).trans ((k2 .r13 (by simp [L1])).trans r13), (W3.regs (.r12, .reg .r12) (by simp [toCalloc])).trans ((k2 .r12 (by simp [L1])).trans r12),
        fwSame hmu (by decide +kernel) h464, fwSame hmu (by decide +kernel) h1000⟩
      perPack := PerPackAt.congr H.perPack C3.hp }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.value_run
