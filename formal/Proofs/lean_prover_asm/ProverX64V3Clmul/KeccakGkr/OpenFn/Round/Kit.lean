module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Alloc
public import ProverX64V3Clmul.KeccakGkr.OpenFn.CutState
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Elems
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Obj
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundState
import ProverAsm.Bus.X64.FoldWindow.Inv
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# What the steps of a round over the step keep, and its calls on the transcript (x86-64)

- `Stay`: the frame off some ranges and some blocks have the same bytes; `Stay.fw`, `Stay.es`, `Stay.blk`: a word of the frame, elements in the frame and in a block;
- `Body.atL`, `AtL.body`: the cuts' `Body` is the kit's `AtL`;
- `bytes_of3`, `words_of1`: an element's bytes are three words;
- `AtCall.addScalar`, `AtCall.duplex`: the two calls.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize DuplexSpec duplexSym addScalarSym addScalarStack)
open ProverAsm.Statement.Bus (EsAt)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- **The frame off the ranges `dr` and the blocks `bl` have the same bytes.** -/
structure Stay (c : OCall) (bl : List Region) (dr : List (Nat × Nat)) (d d' : DataMem) : Prop where
  fr : ∀ j < 840, OffR dr j → d'.get? (c.l + BitVec.ofNat 64 j) = d.get? (c.l + BitVec.ofNat 64 j)
  bl : BlSame bl d d'

/-- The `n` bytes at the code's `o(%rsp)` are off the ranges `dr`. -/
def okF (dr : List (Nat × Nat)) (o n : Nat) : Bool := decide (o + 16 + n ≤ 840) && dr.all fun ab ↦ decide (o + 16 + n ≤ ab.1) || decide (ab.2 ≤ o + 16)

end

public section

/-! ## What stays -/

section
variable {c : OCall} {bl bl' : List Region} {dr dr' : List (Nat × Nat)} {d d1 d2 : DataMem}

theorem Stay.trans (h : Stay c bl dr d d1) (h' : Stay c bl dr d1 d2) : Stay c bl dr d d2 := ⟨fun j hj ho ↦ (h'.fr j hj ho).trans (h.fr j hj ho), h.bl.trans h'.bl⟩

theorem Stay.mono (h : Stay c bl dr d d1) (hb : ∀ b ∈ bl', b ∈ bl) (hd : ∀ x ∈ dr, x ∈ dr') : Stay c bl' dr' d d1 := ⟨fun j hj ho ↦ h.fr j hj fun ab hab ↦ ho ab (hd ab hab), h.bl.sub hb⟩

theorem okF_off {o n j : Nat} (h : okF dr o n = true) (hj : j < n) : o + 16 + j < 840 ∧ OffR dr (o + 16 + j) := by
  simp only [okF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨by omega, fun ab hab hin ↦ ?_⟩
  have := h.2 ab hab
  omega

theorem Stay.get (h : Stay c bl dr d d1) {o n j : Nat} (ho : okF dr o n = true) (hj : j < n) : d1.get? (c.of o + BitVec.ofNat 64 j) = d.get? (c.of o + BitVec.ofNat 64 j) := by
  rw [of_eq, Prove.add_add_ofNat]
  exact h.fr _ (okF_off ho hj).1 (okF_off ho hj).2

/-- A word of the frame. -/
theorem Stay.fw {m m' : MachineData} (h : Stay c bl dr m.dmem m'.dmem) {o v : Nat} (ho : okF dr o 8 = true) (hw : FW c m o v) : FW c m' o v := WordAt.of_agree hw fun _ hi ↦ h.get ho hi

/-- Elements in the frame. -/
theorem Stay.es (h : Stay c bl dr d d1) {o : Nat} {xs : List E} (ho : okF dr o (24 * xs.length) = true) (hw : EsAt d (c.of o) xs) : EsAt d1 (c.of o) xs :=
  ProverAsm.Bus.X64.FoldWindow.esAt_keep hw fun _ hi ↦ h.get ho hi

/-- Blocks that hold what they held at the call. -/
theorem Stay.held {c : OCall} {bl bl' : List Region} {dr : List (Nat × Nat)} {m m' : MachineData} (h : Stay c bl dr m.dmem m'.dmem) (hs : ∀ b ∈ bl', b ∈ bl) (hw : HeldAs c bl' m) : HeldAs c bl' m' := fun b hb q hq ↦ (h.bl b (hs b hb) q hq).trans (hw b hb q hq)

/-- Elements in a block. -/
theorem Stay.blk (h : Stay c bl dr d d1) {b : Region} (hb : b ∈ bl) {xs : List E} (hl : 24 * xs.length ≤ b.2) (hw : EsAt d b.1 xs) : EsAt d1 b.1 xs :=
  ProverAsm.Bus.X64.FoldWindow.esAt_keep hw fun _ hi ↦ h.bl b hb _ (inRange_of_lt _ (by omega))

end

/-! ## An element's words -/

theorem bytes_of3 {d : DataMem} {p : BitVec 64} {x : E} (h0 : WordAt d (p + BitVec.ofNat 64 0) 8 x.c0.lane.toNat) (h1 : WordAt d (p + BitVec.ofNat 64 8) 8 x.c1.lane.toNat) (h2 : WordAt d (p + BitVec.ofNat 64 16) 8 x.c2.lane.toNat) :
    BytesAt d p x.toBytes := ProveLayer.elemAt_bytes.mp (ProveLayer.Rows.Round.elem_words (w := fun i ↦ match i with | 0 => x.c0.lane.toBitVec | 1 => x.c1.lane.toBitVec | _ => x.c2.lane.toBitVec)
      (fun i hi ↦ by interval_cases i; exacts [h0, h1, h2]) fun i hi ↦ by interval_cases i <;> rfl)

theorem words_of1 {d : DataMem} {p : BitVec 64} {x : E} (h : BytesAt d p x.toBytes) :
    WordAt d (p + BitVec.ofNat 64 0) 8 x.c0.lane.toNat ∧ WordAt d (p + BitVec.ofNat 64 8) 8 x.c1.lane.toNat ∧ WordAt d (p + BitVec.ofNat 64 16) 8 x.c2.lane.toNat :=
  ProveLayer.ToRound.elem_words (ProveLayer.elemAt_bytes.mpr h)

section
variable [Host] {k S i : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ σ' : RtState} {s st st' : MachineState} {A : MachineState → Prop}

/-! ## The cuts' body -/

theorem Body.atL (h : Body c lines bl sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + i)) : AtL k c lines bl sp pf pv σ i st := ⟨⟨h.rsp.trans (of_eq c 0), h.df, h.saved, h.run⟩, hpc⟩

theorem AtL.body (h : AtL k c lines bl sp pf pv σ i st) : Body c lines bl sp pf pv σ st.data := ⟨h.rsp.trans (of_eq c 0).symm, h.df, h.saved, h.run⟩

/-- What a state's step keeps of the frame and of the run's blocks. -/
theorem stay_of (he : OEntry c) (R : ORun c lines bl sp pf pv σ st.data) {r : Nat} {G D : BitVec 64 → Prop} {dr dr' : List (Nat × Nat)} (L : LSt c.dc r (KeepBut c σ st.data.dmem G D) dr st.data σ' st'.data) (hd : ∀ x ∈ dr, x ∈ dr')
    {bl' : List Region} (hs : ∀ b ∈ bl', b ∈ bl) (ho : ∀ b ∈ bl', ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q) : Stay c bl' dr' st.data.dmem st'.data.dmem :=
  ⟨fun j hj h ↦ L.frame j hj fun ab hab ↦ h ab (hd ab hab), fun b hb q hq ↦ R.block_keep he (hs b hb) L hq (ho b hb q hq).1 (ho b hb q hq).2⟩

/-- None of the run's blocks is the transcript's. -/
theorem ORun.bl_ps (R : ORun c lines bl sp pf pv σ st.data) : ∀ b ∈ bl, ∀ q, InRange b.1 b.2 q → ¬InRegions (pv.block 1) q ∧ ¬InRange c.ps psSize q := fun b hb q hq ↦
  ⟨fun h ↦ (R.blOff b hb q hq).2.2 (block_blocks (h := hT c pv) h), (R.blOff b hb q hq).2.1⟩

/-! ## The calls -/

/-- **A call of `add_scalar`** on the element at the frame's offset `o`. -/
theorem AtCall.addScalar (hadd : AddScalarAt c.rt S) (hSi : Fits c (addScalarStack S)) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp pf pv σ addScalarSym (i + 1) st)
    (hi : (i, some addScalarSym) ∈ callsIn openCode 0 openCode.length) (hdi : reg st.data .rdi = c.ps) {o : Nat} (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 24 ≤ 840) {x : E}
    (hx : BytesAt st.data.dmem (c.l + BitVec.ofNat 64 o) x.toBytes) (hgr : sp.ground = none) (hlen : pf.length < 2 ^ 61)
    (cont : ∀ st' σ' pv', AtL k c lines bl (observed sp x) (pf ++ x.toBytes) pv' σ' (i + 1) st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Stay c bl [(0, 16)] st.data.dmem st'.data.dmem → Reaches s st' →
      Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hev : Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ ∃ σ' pv', AtL k c lines bl (observed sp x) (pf ++ x.toBytes) pv' σ' (i + 1) st' ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Stay c bl [(0, 16)] st.data.dmem st'.data.dmem) st :=
    H.run.addScalar hadd hSi he H.rsp H.df H.pc hdi hsi ho ho' hx hgr hlen (fun _ h1 _ ↦ .inl h1) fun st' σ' pv' a1 a2 a3 a4 ↦ .done _ (.inr
      ⟨σ', pv', H.back he a1 a4 (fun q hq ↦ ps_stk he H.run hq) a3, a2, stay_of he H.run a4 (fun _ h ↦ h) (fun _ h ↦ h) H.run.bl_ps⟩)
  refine (eventually_reaches hev).bind fun st' ⟨h, hre⟩ ↦ ?_
  rcases h with h | ⟨σ', pv', h1, h2, h3⟩
  · exact .done _ (.inr (.inl (stop_sub (mem_subs hi (by decide +kernel)) h0 H.pc hre h)))
  · exact cont st' σ' pv' h1 h2 h3 (h0.trans hre)

/-- **A call of `duplex`**: the challenge is drawn to the frame's offset `o`. -/
theorem AtCall.duplex {R : MachineState → Prop} (hdup : DuplexSpec) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp pf pv σ duplexSym i st) {o : Nat} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o)
    (hsi : reg st.data .rsi = c.ps) (ho : 16 ≤ o) (ho' : o + 24 ≤ 840) (hgr : sp.ground = none)
    (cont : ∀ st', AtL k c lines bl (sampled sp).2 pf pv σ i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Stay c bl [(0, 16), (o, o + 24)] st.data.dmem st'.data.dmem →
      BytesAt st'.data.dmem (c.l + BitVec.ofNat 64 o) (sampled sp).1.toBytes → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine withReach (P := fun st' ↦ AtL k c lines bl (sampled sp).2 pf pv σ i st' ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ Stay c bl [(0, 16), (o, o + 24)] st.data.dmem st'.data.dmem ∧
      BytesAt st'.data.dmem (c.l + BitVec.ofNat 64 o) (sampled sp).1.toBytes)
    (fun R hR ↦ H.run.duplex hdup he H.rsp H.df H.pc hdi hsi ho ho' hgr fun st' a1 a2 a3 a4 a5 ↦ hR st'
      ⟨H.back he a1 a4 (fun q hq ↦ ps_stk he H.run hq) a3, a2, stay_of he H.run a4 (fun _ h ↦ h) (fun _ h ↦ h) H.run.bl_ps, a5⟩) fun st' ⟨h1, h2, h3, h4⟩ hre ↦ cont st' h1 h2 h3 h4 (h0.trans hre)

end

end

#guard_axioms AtCall.addScalar
#guard_axioms AtCall.duplex

end ProverX64V3Clmul.KeccakGkr.OpenFn
