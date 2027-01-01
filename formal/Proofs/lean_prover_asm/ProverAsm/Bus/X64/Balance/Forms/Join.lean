module

public import ProverAsm.Bus.X64.Balance.ReenterCut
public import ProverAsm.Bus.X64.Balance.Forms.Run
import ProverAsm.Bus.X64.Balance.Steps.Base
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# `prove_balance`'s forms, from cut to cut

`forms_step`: from the return of `prove_products_with` (directive 3467, `AtPoint`) to the head of the loop over the sides (4805, `AtSide` at side 0), or to a refused allocation of the function.

The part's walks (`forms_run`) are on the premise of an entry. The cut is one over the present memory (`Body.at2`), and its end leads back (`Body.leave`). What the part keeps of the memory is its snapshot (`Snap`) at the
start: the facts of the part before (`since`) say that the snapshot is the cut.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Balance
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (XGhost Below XFacts cS fBaseW inW wd TablesP FormOk CoefOk coefL sidesL InBlk)
open ProverAsm.Bus.X64.Balance.Decompose (forms0 sidesRun)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-- The facts of the part before: the ghosts, the runtime and the memory are those of the cut. -/
def since (g0 : Nat → BitVec 64) (σ' : RtState) (d0 : DataMem) : XFacts := fun g σ d ↦ (∀ j, XGhost j → g j = g0 j) ∧ σ = σ' ∧ d = d0

/-- What the forms' part writes of the frame, by the code's offsets, and what it may leave behind. -/
def formGaps : List (Nat × Nat) := [(0, 56), (64, 208), (216, 240), (248, 592), (608, 728), (736, 1096), (1112, 1288), (1416, 1680), (1872, 2408)]

/-- The words of the loop's head that the part writes. -/
def headW : List Write := [slotW 224 (.lit 0), slotW 1088 (.lit 0), slotW 248 (.var 34), slotW 256 (.var 35), slotW 264 (.var 36)] ++
  (List.range 3).flatMap fun i ↦ [slotW (1888 + 24 * i) (.lit 6), slotW (1888 + 24 * i + 8) (.var (78 + i)), slotW (1888 + 24 * i + 16) (.lit 6)]

/-- The buffers of a finished side. -/
def doneBufs (b : BitVec 64) (p : Nat → BitVec 64) : FormBufs := ⟨b, fun t ↦ (p t, wd t), fun _ ↦ (8, 0)⟩

end

public section

/-! ## The forms in memory -/

theorem forms0_at {t : Nat} (ht : t < forms0.size) : t < 6 ∧ forms0[t] = BusForm.new (wd t) := by
  have h6 : t < 6 := ht
  exact ⟨h6, by interval_cases t <;> rfl⟩

theorem zeros_bytes (n : Nat) : (List.replicate n (0 : E)).flatMap E.toBytes = List.replicate (24 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show (0 : E).toBytes = List.replicate 24 0 by decide, show 24 * (n + 1) = 24 + 24 * n by omega, List.replicate_add]

theorem zero_words {d : DataMem} {a : BitVec 64} (h : ∀ j < 3, UsizeAt d (off a (8 * j)) 0) : BytesAt d a (0 : E).toBytes := by
  rw [show (0 : E).toBytes = List.replicate 24 0 by decide]
  intro i hi
  rw [List.length_replicate] at hi
  have hb := ProverAsm.Bus.X64.bytes_of_usizeAt (h (i / 8) (by omega)) (i % 8) (by omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  rw [hb, List.getElem_replicate]
  simp [Sym.byteOf]

theorem wd_range {t : Nat} (ht : t < 6) : 0 < wd t ∧ wd t ≤ 137 := by interval_cases t <;> decide

/-- **A finished side is the six empty forms.** -/
theorem formsAt_new {d : DataMem} {L : List (BitVec 64 × Nat)} {a b : BitVec 64} {p : Nat → BitVec 64} (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hb : (b, 432) ∈ L) (h16 : b.toNat % 16 = 0) (hb0 : b ≠ 0)
    (ht : TablesP d L b p 6) (h0 : UsizeAt d a 6) (h1 : UsizeAt d (off a 8) b.toNat) (h2 : UsizeAt d (off a 16) 6) : FormsAt d a (doneBufs b p) forms0 := by
  refine ⟨⟨⟨6, h0, h1, h2, le_rfl, by decide, hb0, by show b.toNat % 8 = 0; omega⟩, h0⟩, hnw _ hb, rfl, fun t h ↦ ?_⟩
  obtain ⟨h6, he⟩ := forms0_at h
  obtain ⟨⟨hpL, hp0, hp8, hpb⟩, f0, f8, f16, f24, f32, f40⟩ := ht t h6
  obtain ⟨-, hw⟩ := wd_range h6
  have e : ∀ x k, off (off b x) k = off b (x + k) := fun x k ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [he]
  have hsz : (BusForm.new (wd t)).coeffs.size = wd t := by simp [BusForm.new]
  have hls : (BusForm.new (wd t)).coeffs.toList = List.replicate (wd t) 0 := by simp [BusForm.new]
  refine ⟨?_, ?_, ?_, ⟨Nat.zero_le _ |>.trans (by decide : 0 + 0 ≤ 0) |> fun _ ↦ by show (8 : BitVec 64).toNat + 40 * 0 ≤ 2 ^ 64; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, ?_⟩
  · rw [hsz]
    exact ⟨⟨wd t, f0, by rw [show (doneBufs b p).buf = b from rfl, e]; exact f8, by rw [show (doneBufs b p).buf = b from rfl, e]; exact f16, le_rfl, by omega, hp0, hp8⟩, f0⟩
  · rw [hls]
    exact ⟨by rw [List.length_replicate]; exact hnw _ hpL, by rw [zeros_bytes]; exact hpb⟩
  · refine ⟨⟨0, ?_, ?_, ?_, le_rfl, by decide, by show (8 : BitVec 64) ≠ 0; decide, by show (8 : BitVec 64).toNat % 8 = 0; decide⟩, ?_⟩ <;> rw [show (doneBufs b p).buf = b from rfl]
    · rw [e]; exact f24
    · rw [e, e]; exact f32
    · rw [e, e]; exact f40 0 (by decide)
    · rw [e]; exact f24
  · refine zero_words fun j hj ↦ ?_
    rw [show (doneBufs b p).buf = b from rfl, e, e, show 72 * t + 48 + 8 * j = 72 * t + 40 + 8 * (j + 1) by omega]
    exact f40 (j + 1) (by omega)

/-- The blocks of the finished sides are those of their buffers. -/
theorem sidesL_blocks (g : Nat → BitVec 64) (p : Nat → Nat → BitVec 64) (n : Nat) : sidesL g p n = formBlocks (fun l ↦ doneBufs (g (78 + l)) (p l)) n := by
  unfold sidesL formBlocks
  refine List.flatMap_congr fun l _ ↦ congrArg (List.cons _) ?_
  unfold coefL
  rw [List.map_eq_flatMap]
  refine List.flatMap_congr fun t ht ↦ ?_
  have := (wd_range (List.mem_range.mp ht)).1
  show [(p l t, 24 * wd t)] = vb 24 (p l t, wd t) ++ vb 40 (8, 0)
  unfold vb
  rw [ite_eq_right (by show wd t ≠ 0; omega), ite_eq_left rfl, List.append_nil]

/-! ## The stretch -/

section
variable [Host] {k : Nat} {c : Call} {F : Fix} {z : BitVec 64 × Nat} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState}

omit [Host] in
/-- The bytes of a word of the frame. -/
theorem fw_bytes {m : MachineData} {o v : Nat} (h : FW c m o v) {x : BitVec 64} (hx : x.toNat = v) : ∀ i < 8,
    m.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i) := fun i hi ↦ by
  subst hx
  have hw := WordAt.get? h hi
  rw [show rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + 8 + i) = bf c.m0 o + BitVec.ofNat 64 i by
    rw [bf, show o + 8 + i = 8 + o + i by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    show _ - 2464#64 + (8#64 + _ + _) = _ - 2456#64 + _ + _
    generalize BitVec.ofNat 64 i = x
    generalize BitVec.ofNat 64 o = y
    bv_omega]
  exact hw.trans (congrArg some (toNat_word _ _))

/-- A word of the frame from a word of a cut. -/
theorem fw_of_known {A : Cut2} {m1 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m1 fsz Out H A P g st rel) (hm : rspOf m1 = rspOf c.m0) (hr : A.rs = rsF) {o : Nat} {v : Sym} (hw : slotW o v ∈ A.words) :
    UsizeAt st.data.dmem (bf c.m0 o) (v.eval (A.envAt k g st.data)).toNat := by
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ ?_
  have h := hA.m.known _ hw i hi
  have hb : (A.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    show ((A.regions g)[0]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hr]
    show g 17 = _
    rw [← hm, ← hA.fixed.base]
    bv_omega
  have e : bf c.m0 o + BitVec.ofNat 64 i = (A.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8 + i) := by
    rw [hb, bf, show o + 8 + i = 8 + o + i by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    show _ - 2456#64 + _ + _ = _ - 2464#64 + (8#64 + _ + _)
    generalize BitVec.ofNat 64 i = x
    generalize BitVec.ofNat 64 o = y
    bv_omega
  rw [e]
  exact h

omit [Host] in
theorem cS_rs : cS.rs = rsF := rfl

omit [Host] in
theorem cS_labels : cS.labels = labsF := rfl

omit [Host] in
theorem cS_regs : cS.regs = [(.rsp, .ptr 0 8)] := rfl

omit [Host] in
theorem cS_words : cS.words = baseW ++ inW := rfl

omit [Host] in
theorem cS_born : cS.born = [] := rfl

omit [Host] in
theorem cS_aliases : cS.aliases = [] := rfl

omit [Host] in
theorem cS_vregs : cS.vregs = [] := rfl

omit [Host] in
theorem cS_bounds : cS.bounds = [] := rfl

omit [Host] in
theorem inW_framed : framed inW = true := by decide +kernel

omit [Host] in
theorem form_frame : frameChk formGaps fBaseW = true := by decide +kernel

omit [Host] in
theorem form_clear : words0Clear formGaps = true ∧ wordsPClear formGaps = true ∧ sidesClear formGaps = true ∧ clear formGaps 1096 = true ∧ clear formGaps 1392 24 = true := by decide +kernel

omit [Host] in
theorem fBaseW_cD : ∀ w ∈ fBaseW, w ∈ (cD 0).words := by decide +kernel

omit [Host] in
/-- The words of `inW` that are no ghosts: the result's address, the layouts' addresses. -/
theorem inW_rest : ∀ w ∈ inW, (∀ j, w.v ≠ .var j) → w = slotW 1288 (.ptr 1 0) ∨ ∃ l < 3, w = slotW (1696 + 64 * l) (.ptr 0 (1304 + 32 * l : Nat)) := by
  have h : ∀ w ∈ inW, (match w.v with | .var _ => true | _ => false) = true ∨ w = slotW 1288 (.ptr 1 0) ∨ ∃ l < 3, w = slotW (1696 + 64 * l) (.ptr 0 (1304 + 32 * l : Nat)) := by decide +kernel
  intro w hw hv
  refine (h w hw).resolve_left fun hx ↦ ?_
  cases e : w.v <;> rw [e] at hx <;> first | exact absurd hx Bool.false_ne_true | exact hv _ e

/-- The words of `inW` that are no ghosts, in the memory of a cut that has the result's and the layouts' addresses. -/
theorem inW_bytes {d : MachineData} (hout : FW c d 1288 (reg c.m0 .rdi).toNat) (hlay : ∀ l < 3, FW c d (1696 + 64 * l) (bf c.m0 (1296 + 32 * l)).toNat) {C : Cut2} (hrs : C.rs = rsF) {g : Nat → BitVec 64}
    (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h5 : g 5 = reg c.m0 .rdi) {w : Write} (hw : w ∈ inW) (hv : ∀ j, w.v ≠ .var j) {i : Nat} (hi : i < 8) :
    d.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (C.envAt k g d)) i) := by
  have hb0 : (C.envAt k g d).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    show ((C.regions g)[0]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs]
    exact h17
  have hb1 : (C.envAt k g d).base 1 = reg c.m0 .rdi := by
    show ((C.regions g)[1]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hrs]
    exact h5
  rcases inW_rest w hw hv with rfl | ⟨l, hl, rfl⟩
  · refine fw_bytes hout ?_ i hi
    show ((C.envAt k g d).base 1 + 0#64).toNat = _
    rw [hb1, BitVec.add_zero]
  · refine fw_bytes (hlay l hl) (congrArg BitVec.toNat ?_) i hi
    show (C.envAt k g d).base 0 + BitVec.ofInt 64 ((1304 + 32 * l : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast, bf, show 1304 + 32 * l = 8 + (1296 + 32 * l) by omega, BitVec.ofNat_add]
    show _ - 2464#64 + (8#64 + _) = _ - 2456#64 + _
    generalize BitVec.ofNat 64 (1296 + 32 * l) = y
    bv_omega

omit [Host] in
/-- The facts of the start of the forms' part, at a state `d` with the data memory of the entry `m1`. -/
theorem start_ps [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {a : BalanceArgs} {m1 d : MachineData} (hd : d.dmem = m1.dmem) (hdf : d.df = false) (hB : BalanceInputs rt S σ a m1) (hi : rt.Inv σ m1.dmem) :
    Forms.PS rt σ m1 a (since (cutG inW m1) σ d.dmem) (cutG inW m1) d := by
  have h0 := rtAt_entry hB.toBalanceEntry hi
  have hrt : ProverAsm.Bus.X64.RtAt rt σ m1 σ d := ⟨hd ▸ h0.1, hd ▸ h0.2.1, h0.2.2⟩
  have hf : ProverAsm.Bus.X64.Balance.Fresh σ m1 σ d := ⟨fun _ _ hn ↦ by rw [hd]; exact hn, fun _ hb hn ↦ absurd hb hn⟩
  exact ⟨hdf, fun _ _ ↦ by rw [hd], cutG_args inW_framed, σ, hrt, ⟨fun _ _ ↦ rfl, rfl, rfl⟩, hf⟩

omit [Host] in
theorem cS_i : cS.i = 3467 := rfl

/-- `inW_bytes` at the start's ghosts. -/
theorem AtPoint.ptrs (h : AtPoint c F z pv s sp bytes σ' lines st.data) : ∀ w ∈ inW, (∀ j, w.v ≠ .var j) → ∀ i < 8, st.data.dmem.get? (rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (w.off + i)) =
    some (Sym.byteOf (w.v.eval (cS.envAt k (cutG inW (here c.m0 st.data)) st.data)) i) := fun _ hw hv _ hi ↦ by
  have h17 : cutG inW (here c.m0 st.data) 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := cutG_base inW_framed
  have h5 : cutG inW (here c.m0 st.data) 5 = reg c.m0 .rdi := cutG_result inW_framed
  exact inW_bytes h.words0.out (fun l hl ↦ (h.sides.layout l hl).1) cS_rs h17 h5 hw hv hi

/-- **The cut at 3467 is the start of the forms' part**, over the present memory. -/
theorem AtPoint.start (hE : AtEntry c) (hS : fsz ≤ c.S) (h : AtPoint c F z pv s sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + cS.i)) (hown : ∀ b ∈ psBlocks c pv, b ∈ psBlocks c pv ++ F.blocks c.a ++ vb 24 z)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P (cutG inW (here c.m0 st.data)) st.data) :
    At2 k (here c.m0 st.data) fsz (Quiet σ' c.S (sentArgs c.a pv sp bytes) (here c.m0 st.data)) (Hp σ' (here c.m0 st.data)) cS P (cutG inW (here c.m0 st.data)) st (rtRel σ'.own) := by
  refine h.body.at2 hE h.sent hown hS inW_framed hpc cS_rs cS_labels cS_regs cS_words cS_born cS_aliases cS_vregs ?_ h.ptrs hP
  intro q hq
  rw [cS_bounds] at hq
  cases hq

omit [Host] in
theorem headW_mem : ∀ w ∈ headW, w ∈ (cD 0).words := by decide +kernel

omit [Host] in
theorem formsW_mem {i : Nat} (hi : i < 3) : ∀ w ∈ [slotW (1888 + 24 * i) (.lit 6), slotW (1888 + 24 * i + 8) (.var (78 + i)), slotW (1888 + 24 * i + 16) (.lit 6)], w ∈ headW := fun _ hw ↦
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hw⟩)

omit [Host] in
theorem cD_rs (i : Nat) : (cD i).rs = rsF := rfl

section
variable {A : Cut2} {m1 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {rel : Option (BitVec 64 → Prop)}
  (hA : At2 k m1 fsz Out H A P g st rel) (hm : rspOf m1 = rspOf c.m0) (hr : A.rs = rsF) {o : Nat}
include hA hm hr

theorem var_of_known {j : Nat} (hw : slotW o (.var j) ∈ A.words) : UsizeAt st.data.dmem (bf c.m0 o) (g j).toNat := fw_of_known hA hm hr hw

theorem lit_of_known {n : Nat} (hn : n < 2 ^ 64) (hw : slotW o (.lit n) ∈ A.words) : UsizeAt st.data.dmem (bf c.m0 o) n := by
  have h := fw_of_known hA hm hr hw
  rwa [show ((Sym.lit n).eval (A.envAt k g st.data)).toNat = n from (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hn)] at h

end

/-- The loop's head: its words in memory, by the code's offsets. -/
theorem head_words {m1 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {rel : Option (BitVec 64 → Prop)}
    (hD : At2 k m1 fsz Out H (cD 0) P g st rel) (hm : rspOf m1 = rspOf c.m0) :
    (UsizeAt st.data.dmem (bf c.m0 224) 0 ∧ UsizeAt st.data.dmem (bf c.m0 1088) 0) ∧
      (UsizeAt st.data.dmem (bf c.m0 248) (g 34).toNat ∧ UsizeAt st.data.dmem (bf c.m0 256) (g 35).toNat ∧ UsizeAt st.data.dmem (bf c.m0 264) (g 36).toNat) ∧
        ∀ i < 3, UsizeAt st.data.dmem (bf c.m0 (1888 + 24 * i)) 6 ∧ UsizeAt st.data.dmem (bf c.m0 (1888 + 24 * i + 8)) (g (78 + i)).toNat ∧ UsizeAt st.data.dmem (bf c.m0 (1888 + 24 * i + 16)) 6 := by
  have hr := cD_rs 0
  have hb : ∀ w ∈ [slotW 224 (.lit 0), slotW 1088 (.lit 0), slotW 248 (.var 34), slotW 256 (.var 35), slotW 264 (.var 36)], w ∈ (cD 0).words := fun _ hw ↦ headW_mem _ (List.mem_append_left _ hw)
  have a6 := fun i (hi : i < 3) w hw ↦ headW_mem w (formsW_mem hi w hw)
  simp only [List.forall_mem_cons] at hb a6
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := hb
  exact ⟨⟨lit_of_known hD hm hr (by decide) a1, lit_of_known hD hm hr (by decide) a2⟩, ⟨var_of_known hD hm hr a3, var_of_known hD hm hr a4, var_of_known hD hm hr a5⟩,
    fun i hi ↦ ⟨lit_of_known hD hm hr (by decide) (a6 i hi).1, var_of_known hD hm hr (a6 i hi).2.1, lit_of_known hD hm hr (by decide) (a6 i hi).2.2.1⟩⟩

omit [Host] in
/-- The claims' `Vec` with no claim. -/
theorem claimsAt_none {d : DataMem} {a : BitVec 64} (h0 : UsizeAt d a 0) (h1 : UsizeAt d (off a 8) 8) (h2 : UsizeAt d (off a 16) 0) : ClaimsAt d a ⟨(8, 0), fun _ ↦ 0⟩ [] :=
  ⟨⟨⟨0, h0, h1, h2, le_rfl, by decide, by show (8 : BitVec 64) ≠ 0; decide, by show (8 : BitVec 64).toNat % 8 = 0; decide⟩, h0⟩, by show (8 : BitVec 64).toNat + 56 * 0 ≤ 2 ^ 64; decide, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

omit [Host] in
theorem sidesAt_zero {a : BalanceArgs} {sp0 : Sponge} (h : transcriptRun (busAt a.L a.colsA 1) sp0 = some (s, sp, bytes)) : transcriptRun (sidesAt a 0) sp0 = some ((s, [], []), sp, bytes) := by
  rw [sidesAt, transcriptRun_bind, h]
  simp [sidesRun, transcriptRun]

/-- **The end of the forms' part is the cut at 4805.** -/
theorem AtPoint.finish (hE : AtEntry c) (hS : fsz ≤ c.S) (h : AtPoint c F z pv s sp bytes σ' lines st.data) {a1 : BalanceArgs} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st' : MachineState} (hA : At2 k (here c.m0 st.data) fsz Out H cS P g st (rtRel σ'.own))
    (hD : At2 k (here c.m0 st.data) fsz Out H (cD 0) (Forms.PD c.rt c.S σ' (here c.m0 st.data) a1 (since g σ' st.data.dmem)) g' st' (rtRel σ'.own)) :
    ∃ Fs σ'', AtSide c 0 F z Fs ⟨(8, 0), fun _ ↦ 0⟩ pv s [] [] sp bytes σ'' lines st'.data := by
  obtain ⟨hdf, -, σ'', Lc, L, ⟨hrt, hk, ⟨σS, dS, gS, ⟨hX1, rfl, rfl⟩, hgS, hl, -, -, hc, hLs⟩, hBl, -, hfh⟩, ⟨p, hperm, hside⟩, rfl, h34, h35, h36⟩ := hD.p
  have hS' : 2464 ≤ c.S := hS
  rw [List.nil_append] at hBl hLs
  have hc' : ∀ q, st'.data.dmem.get? q ≠ st.data.dmem.get? q → σS.own q ∨ st.data.dmem.get? q = none ∨ Below c.S c.m0 q := hc
  have hg : ∀ j, XGhost j → g' j = g j := fun j hj ↦ (hgS j hj).symm.trans (hX1 j hj)
  have hrm : rspOf (here c.m0 st.data) = rspOf c.m0 := rfl
  have hsp : rspOf st'.data = rspOf st.data := by
    have e1 := hD.m.regs .rsp (.ptr 0 8) rfl
    have e2 := hA.m.regs .rsp (.ptr 0 8) rfl
    refine Eq.trans e1 (Eq.trans ?_ e2.symm)
    show g' 17 + _ = g 17 + _
    rw [hg 17 ⟨by decide, by decide, by decide, by decide⟩]
  rw [sidesL_blocks] at hperm
  have hnew : ∀ b ∈ formBlocks (fun l ↦ doneBufs (g' (78 + l)) (p l)) 3, b ∈ L := fun b hb ↦ hperm.mem_iff.mpr hb
  have hnd : L.Nodup := hBl.1.imp_of_mem (S := fun a b ↦ a ≠ b) fun {a b} ha _ hab he ↦ by
    subst he
    have := (hBl.2 a ha).1
    unfold Apart at hab
    omega
  obtain ⟨hps, hsame⟩ := h.body.still hE (by omega) hc'
  have body := h.body.leave hE hS' (new := formBlocks (fun l ↦ doneBufs (g' (78 + l)) (p l)) 3) hsp hdf hrt hk hl hfh hc' (fun _ hq ↦ below_mine hE (by omega) hq)
    (fun b hb ↦ ⟨(hBl.2 b (hnew b hb)).2.2, fun q hq ↦ by
      have hx := (hBl.2 b (hnew b hb)).2.1
      obtain ⟨i, hi, rfl⟩ := exists_off hq
      exact (hx.2.2 i hi).1⟩) (hperm.nodup_iff.mp hnd)
  have stay : Stay c formGaps (psBlocks c pv ++ F.blocks c.a ++ vb 24 z) st.data st'.data :=
    ⟨frame_same hA hD rfl rfl hg form_frame (fun _ hw ↦ hw) fBaseW_cD, hsame⟩
  obtain ⟨⟨w1, w2⟩, ⟨w3, w4, w5⟩, w6⟩ := head_words (c := c) hD hrm
  rw [h34] at w3
  rw [h35] at w4
  rw [h36] at w5
  have hFb : ∀ b ∈ F.blocks c.a, b ∈ psBlocks c pv ++ F.blocks c.a ++ vb 24 z := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx ↦ (hBl.2 x hx).2.1.2.1
  have s1 : Sent c pv sp bytes σ'' st'.data := h.sent.keep (fun b _ hb ↦ hl b hb) hps fun b hb ↦ hsame b (List.mem_append_left _ (List.mem_append_left _ hb))
  have s2 := h.words0.keep hE h.body body stay form_clear.1 fun b hb ↦ hFb b (List.mem_cons_of_mem _ hb)
  have s3 := h.wordsP.keep stay form_clear.2.1
  have s4 := h.sides.keep stay form_clear.2.2.1 (hFb _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))) (hFb _ List.mem_cons_self)
  have s5 := stay.fw h.nPub form_clear.2.2.2.1 (by omega)
  have s6 := h.point.keep stay form_clear.2.2.2.2 fun b hb ↦ List.mem_append_right _ hb
  have s7 := claimsAt_none w3 (by rw [bf_off]; exact w4) (by rw [bf_off]; exact w5)
  have s8 : ∀ i < 3, FormsAt st'.data.dmem (bf c.m0 (1888 + 24 * i)) (doneBufs (g' (78 + i)) (p i)) (if i < 0 then ([] : List (Array BusForm)).getD i #[] else forms0) := fun i hi ↦ by
    rw [ite_eq_right (Nat.not_lt_zero i)]
    obtain ⟨hb, h16, ht⟩ := hside i hi
    obtain ⟨m0, m1, m2⟩ := w6 i hi
    exact formsAt_new hnw hb h16 (hrt.2.1.1.2.2 _ (hBl.2 _ hb).2.2).2.2.1 ht m0 (by rw [bf_off]; exact m1) (by rw [bf_off]; exact m2)
  exact ⟨fun l ↦ doneBufs (g' (78 + l)) (p l), σ'', ⟨(List.append_nil _).symm ▸ body, s1, sidesAt_zero h.walked, s2, s3, s4, s5, s6, s7, s8⟩, by decide, ProverAsm.Bus.X64.wordAt_of_usizeAt w1, ProverAsm.Bus.X64.wordAt_of_usizeAt w2⟩

/-- `__rust_alloc` on a stack of 16 bytes more than the library's. -/
theorem rust_alloc {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat} (hB : BusCalls rt S0 Sw tb cell offS) : RustAllocSpec rt (S0 + 16) := by
  obtain ⟨-, -, -, -, -, -, hmal, -, -, hpm, -⟩ := hB.contracts.1
  obtain ⟨_, hk⟩ := hB.list (_, ProverX64V3Clmul.Isa.RustcRustAlloc.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 42) rfl⟩)
  exact X64.RustAlloc.rust_alloc_spec hk (hmal.up (Nat.le_add_right S0 16)) hpm le_rfl

/-- **From the return of `prove_products_with` to the head of the loop over the sides** (directives 3467 to 4805), or a refused allocation. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem forms_step {S0 Sw : Nat} {offS : Nat} {s0 : MachineState} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c)
    (h : AtPoint c F z pv s sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 3467)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 4805) ∧ ∃ Fs Cs σ'', AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ'' lines st'.data) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : fsz ≤ c.S := by show 2464 ≤ c.S; omega
  obtain ⟨-, -, -, -, hset, -, hmal, -⟩ := hB.contracts.1
  have hown : ∀ b ∈ psBlocks c pv, b ∈ psBlocks c pv ++ F.blocks c.a ++ vb 24 z := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  have hin := h.body.enter hE h.sent (.self hown h.body)
  have hA := h.start hE hS2 (by rw [cS_i]; exact hpc) hown (start_ps rfl h.body.call.df hin h.body.inv)
  have hra := rust_alloc hB
  refine (Forms.forms_run hp (hmal.up (Nat.le_add_right S0 16)) hra (hset.up (Nat.le_add_right S0 16)) (by show S0 + 16 + 2464 ≤ c.S; omega) (fun h0 q hq ↦ ?_) hin (leafJob_allocs hB.list) hr hA).mono fun st' h' ↦ h'.symm.imp (fun ⟨g, hD⟩ ↦ ?_) id
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
    have hx : ∀ o ∈ [144, 160, 192, 208, 272, 896, 976, 1248, 1872, 2368, 2384], (o + 8) % 16 = 8 ∧ o + 8 ≤ fsz := by decide
    exact Steps.alignFact_ok hin hS2 h0 (hx o ho).1 (hx o ho).2
  · obtain ⟨Fs, σ'', hs⟩ := h.finish hE hS2 hA hD
    exact ⟨hD.pc, Fs, _, σ'', hs⟩

end

#guard_axioms forms_step

end

end ProverAsm.Bus.X64.Balance.CutState
