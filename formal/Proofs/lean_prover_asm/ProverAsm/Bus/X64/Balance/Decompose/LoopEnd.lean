module

public import ProverAsm.Bus.X64.Balance.Decompose.Chain
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Heavy

/-!
# The end of the sides' loop is a cut of the function

`AtSide.loopEnd`: at the loop's end (5321) the function holds the three sides' forms and the claims (`AtClaims`), over the same buffers of the parts before as at the loop's head. The words of the frame that no step of the loop changes
name them (`still_cover`), and what they hold is given by the same data at both ends (`StaticAt.same`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64 ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages
open ProverAsm.Bus.X64.Stages
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Forms (InBlk Blocks)
open ProverAsm.Bus.X64.Balance.Decompose hiding sideW Held jobsW
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

public section

/-- A word of the loop that no step changes: a ghost of the origin, or an address in the frame or in the result. -/
def stillW (w : Write) : Bool := w.r == 0 && w.n == 8 && match w.v with
  | .var j => decide (31 ≤ j ∧ j < 78 ∧ j ≠ 34 ∧ j ≠ 35 ∧ j ≠ 36)
  | .ptr r _ => decide (r ≤ 1)
  | _ => false

/-- The ranges of the frame that the loop may change. -/
def endL : List (Nat × Nat) := [(0, 56), (64, 208), (216, 240), (248, 592), (608, 728), (736, 1096), (1112, 1288), (1416, 1680), (1872, 2528)]

theorem still_cover : ∀ i < 2528, (∀ r ∈ endL, i < r.1 ∨ r.2 ≤ i) → ∃ w ∈ loopW, stillW w = true ∧ w.off ≤ i + 8 ∧ i + 8 < w.off + 8 := by decide +kernel

section
variable {a : BalanceArgs} {m0 m0' : MachineData} {w zeta : List E} {beta : E} {g g' : Nat → BitVec 64} {md md' : MachineData}

theorem usize_same {d d' : DataMem} {p : BitVec 64} {v : Nat} (h : UsizeAt d p v) (h' : UsizeAt d' p v) {i : Nat} (hi : i < 8) : d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
  (h'.2 i hi).trans (h.2 i hi).symm

theorem es_same {d d' : DataMem} {p : BitVec 64} {xs : List E} (h : EsAt d p xs) (h' : EsAt d' p xs) {i : Nat} (hi : i < 24 * xs.length) : d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) := by
  have hl : i < (xs.flatMap E.toBytes).length := by rw [length_flatMap_toBytes]; exact hi
  exact (h'.2 i hl).trans (h.2 i hl).symm

/-- **The same data at the same places are the same bytes.** -/
theorem StaticAt.same (h : StaticAt a m0 w beta zeta g md.dmem) (h' : StaticAt a m0' w beta zeta g' md'.dmem) (hg : ∀ j, LoopG j → g' j = g j) (h4 : stackArg m0' 4 = stackArg m0 4) : ∀ x ∈ staticRegs a w zeta g, RegKept md md' x.1 x.2 := by
  obtain ⟨⟨hz, -⟩, ⟨hw, -⟩, hs, -, -, hp⟩ := h
  obtain ⟨⟨hz', -⟩, ⟨hw', -⟩, hs', -, -, hp'⟩ := h'
  rw [hg 55 (by unfold LoopG; decide)] at hz'
  rw [hg 37 (by unfold LoopG; decide)] at hw'
  rw [hg 38 (by unfold LoopG; decide)] at hp'
  have side : ∀ l < 3, ∀ x ∈ sideRegs a w g l, RegKept md md' x.1 x.2 := fun l hl x hx i hi ↦ by
    obtain ⟨-, -, a1, -, -, a2, -⟩ := hs l hl
    obtain ⟨-, -, b1, -, -, b2, -⟩ := hs' l hl
    rw [hg (59 + 7 * l) (by unfold LoopG; omega)] at b1
    rw [hg (43 + 4 * l) (by unfold LoopG; omega)] at b2
    simp only [sideRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact es_same a1 b1 hi
    · dsimp only at hi ⊢
      have := usize_same (a2.2 (i / 8) (by omega)) (b2.2 (i / 8) (by omega)) (i := i % 8) (Nat.mod_lt _ (by decide))
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at this
  intro x hx
  simp only [staticRegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (((rfl | rfl | rfl) | hx) | hx) | hx
  · exact fun i hi ↦ es_same hz hz' hi
  · exact fun i hi ↦ es_same hw hw' hi
  · intro i hi
    dsimp only at hi ⊢
    obtain ⟨a1, a2⟩ := hp (i / 16) (by omega)
    obtain ⟨b1, b2⟩ := hp' (i / 16) (by omega)
    have e : pubAddr a m0' (i / 16) = pubAddr a m0 (i / 16) := by unfold pubAddr; rw [h4]
    rw [e] at b1
    by_cases h8 : i % 16 < 8
    · have := usize_same a1 b1 h8
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (i / 16) + i % 16 = i by omega] at this
    · have := usize_same a2 b2 (i := i % 16 - 8) (by omega)
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this
  · exact side 0 (by decide) x hx
  · exact side 1 (by decide) x hx
  · exact side 2 (by decide) x hx

/-- A `Vec` whose header names the buffer. -/
theorem vecOf_hdr {d : DataMem} {p q : BitVec 64} {b : BitVec 64 × Nat} {len : Nat} (h : VecAt d p q len) (hh : HdrAt d p b) : VecOf d p b len ∧ q = b.1 := by
  have e : q = b.1 := by
    obtain ⟨_, -, h8, -⟩ := h
    exact BitVec.eq_of_toNat_eq (usize_eq h8 hh.2)
  exact ⟨⟨e ▸ h, hh.1⟩, e⟩

/-- **A side's forms**, their buffers by name. -/
theorem formsAt_of {d : DataMem} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {B : FormBufs} {fs : Array BusForm} (h : FormsIn d L B.buf fs) (hv : VecOf d p (B.buf, 6) 6) (hw : NoWrap B.buf 432)
    (hx : ∀ t < 6, HdrAt d (off B.buf (72 * t)) (B.coeffs t) ∧ HdrAt d (off B.buf (72 * t + 24)) (B.prods t)) : FormsAt d p B fs := by
  refine ⟨hv, hw, h.2.1, fun t ht ↦ ?_⟩
  obtain ⟨⟨p1, ⟨v1, e1⟩, -⟩, ⟨p2, v2, e2, -⟩, hk, -⟩ := h.2.2 t ht
  obtain ⟨x1, x2⟩ := hx t (by rw [← h.2.1]; exact ht)
  rw [show off B.buf (72 * t + 24) = off (off B.buf (72 * t)) 24 by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]] at x2
  rw [Array.length_toList] at v1
  obtain ⟨y1, rfl⟩ := vecOf_hdr v1 x1
  obtain ⟨y2, rfl⟩ := vecOf_hdr v2 x2
  exact ⟨y1, e1, y2, e2, hk⟩

end

section
variable [Host] {k : Nat} {c : Call} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv pv1 : VecHdr} {s : BusState} {sp sp1 : Sponge} {bytes bytes1 : List UInt8} {σ' σ1 : RtState} {lines lines1 : Nat → BitVec 64 × Nat} {R : List (BitVec 64 × Nat)}
  {d0 m1 : MachineData} {st : MachineState} {C : Cut2} {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)}

/-- A word of a cut, in the function's terms. -/
theorem cut_usize (hA : At2 k (here c.m0 m1) fsz Out H C P g st rel) (hrs : C.rs[0]? = some (17, fsz + 72)) (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) {o : Nat} {v : Sym} (hw : slotW o v ∈ C.words) :
    UsizeAt st.data.dmem (bf c.m0 o) (v.eval (C.envAt k g st.data)).toNat := by
  refine ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ ?_
  have h := hA.m.known _ hw i hi
  have b0 : (C.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz := Env.base_eq (Decompose.region0 hrs h17)
  have e : (C.envAt k g st.data).base (slotW o v).r + BitVec.ofNat 64 ((slotW o v).off + i) = bf c.m0 o + BitVec.ofNat 64 i := by
    show (C.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + 8 + i) = _
    rw [b0, ← bf_slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e] at h
  exact h

/-- **The words that no step changes** have the same bytes at any two cuts of the loop. -/
theorem still_same {m2 : MachineData} {st' : MachineState} {C' : Cut2} {g' : Nat → BitVec 64} {P' : (Nat → BitVec 64) → MachineData → Prop} {Out' : BitVec 64 → Prop} {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {rel' : Option (BitVec 64 → Prop)}
    (hA : At2 k (here c.m0 m1) fsz Out H C P g st rel) (hA' : At2 k (here c.m0 m2) fsz Out' H' C' P' g' st' rel') (hrs : C.rs = rsF) (hrs' : C'.rs = rsF) (hw : ∀ w ∈ loopW, w ∈ C.words) (hw' : ∀ w ∈ loopW, w ∈ C'.words)
    (hg : ∀ j, LoopG j → g' j = g j) : FrSame c.m0 2456 (2456 + 8 + 64) endL st.data.dmem st'.data.dmem := fun i hi hL ↦ by
  obtain ⟨w, hwm, hs, h1, h2⟩ := still_cover i hi hL
  simp only [stillW, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨r0, n8⟩, hv⟩ := hs
  have k1 := hA.m.known w (hw w hwm) (i + 8 - w.off) (by omega)
  have k2 := hA'.m.known w (hw' w hwm) (i + 8 - w.off) (by omega)
  have e17 : ∀ {m : MachineData} {C : Cut2} {P Out H rel} {g : Nat → BitVec 64} {st : MachineState}, At2 k (here c.m0 m) fsz Out H C P g st rel → C.rs = rsF → (C.envAt k g st.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz ∧ (C.envAt k g st.data).base 1 = reg c.m0 .rdi := fun {m C P Out H rel g st} hA hr ↦ by
    refine ⟨Env.base_eq (Decompose.region0 (by rw [hr]; rfl) (base_at hA)), ?_⟩
    show ((C.regions g)[1]?.map (·.1)).getD 0 = _
    rw [Cut.regions_get, hr]
    exact hA.fixed.regs .rdi
  obtain ⟨b0, b1⟩ := e17 hA hrs
  obtain ⟨b0', b1'⟩ := e17 hA' hrs'
  rw [r0, show w.off + (i + 8 - w.off) = i + 8 by omega] at k1 k2
  rw [b0, bf_slot] at k1
  rw [b0', bf_slot] at k2
  refine k2.trans (Eq.trans ?_ k1.symm)
  have e : w.v.eval (C'.envAt k g' st'.data) = w.v.eval (C.envAt k g st.data) := by
    cases hx : w.v with
    | var j => rw [hx] at hv; exact hg j (show LoopG j from (of_decide_eq_true (p := 31 ≤ j ∧ j < 78 ∧ j ≠ 34 ∧ j ≠ 35 ∧ j ≠ 36) hv))
    | ptr r n =>
      rw [hx] at hv
      have hr : r ≤ 1 := of_decide_eq_true hv
      show (C'.envAt k g' st'.data).base r + _ = (C.envAt k g st.data).base r + _
      interval_cases r
      · rw [b0, b0']
      · rw [b1, b1']
    | _ => rw [hx] at hv; exact absurd hv Bool.false_ne_true
  rw [e]

/-- **The loop's end is the cut at 5321.** -/
theorem AtSide.loopEnd (hE : AtEntry c) (hS : fsz ≤ c.S) {st0 : MachineState} (h0 : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines st0.data) (hpc : st0.pc = Host.addrOf (k + 4805))
    (h : Over k c cX (fun σ m a ↦ PDec c.rt c.S σ m a ⟨c.a.ps.sponge, c.a.ps.proof, headG c st0.data⟩ 3) st) :
    st.pc = Host.addrOf (k + 5321) ∧ ∃ Fs' Cs' pv' fs cs sp' bytes' σ'' lines', AtClaims c F z Fs' Cs' pv' s fs cs sp' bytes' σ'' lines' st.data := by
  have hO := h0.loopFrom hE
  have hl0 := h0.live_blocks hE
  obtain ⟨n0, -, -, n9, -⟩ := h0.named
  have hSt0 := h0.static hE
  obtain ⟨m2, σ2, lines2, R2, pv2, sp2, bytes2, hb2, hs2, g2, hA0⟩ := h0.loopStart hE hS hpc
  have hG2 : ∀ j, LoopG j → g2 j = headG c st0.data j := by
    obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, -, -, fs, cs, sp', bytes', L, -, hT, -⟩ := hA0.p
    exact let ⟨_, _, _, _, _, h⟩ := hT; h
  obtain ⟨m1, σ1, lines1, R, pv1, sp1, bytes1, hb1, hs1, g, hA⟩ := h
  have hP := hA.p
  obtain ⟨hdf, hin, hag, σ, hrt, hsin, w, beta, zeta, sp', bytes', hM, hDS, hDL, fs, cs, sp3, bytes3, L, hrun, hT, hWf, hBl, hC, hF, ⟨-, hX⟩, -⟩ := hP
  have hen := hb1.enter hE hs1 (Counts.all hb1)
  have h30 : g 30 = balancePs c.m0 := by
    have := Forms.args_ofNat hen hag (k := 7) (by decide)
    rw [hb1.stackArg hE (by decide) (by decide)] at this
    exact this
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := base_at hA
  have hG : ∀ i, LoopG i → g i = headG c st0.data i := let ⟨_, _, _, _, _, h⟩ := hT; h
  obtain ⟨pv3, hb, hst⟩ := hb1.loopBack hE hs1 hS hA rfl rfl (fun w hw ↦ by simp [cX, cD, baseW, hw]) rfl rfl hdf hrt hsin hDL hBl hT hWf.2 hO.proof h30 hO.inj
  -- the prover before the loop is the same
  have hw0 := sidesAt_walked h0.side.walked
  have hm0 := prefix_run hw0
  have hM' : transcriptRun (prefixScript c.a) c.a.ps.sponge = some ((w, beta, zeta), sp', bytes') := hM
  rw [hm0] at hM'
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ : (s.w = w ∧ s.beta = beta ∧ s.point = zeta) ∧ sp = sp' ∧ bytes = bytes' := by simpa using hM'
  have hrun : transcriptRun (sidesRun c.a (s.w, s.beta, s.point) 3) sp = some ((fs, cs), sp3, bytes3) := hrun
  have hwalk : transcriptRun (sidesAt c.a 3) c.a.ps.sponge = some ((s, fs, cs), sp3, bytes ++ bytes3) := by
    rw [sidesAt, transcriptRun_bind, hw0, Option.bind_some, transcriptRun_bind, hrun]
    simp [transcriptRun]
  have hSt : StaticAt c.a (here c.m0 m1) s.w s.beta s.point g st.data.dmem := hDS.at
  have kept := hSt0.same hSt hG ((hb1.stackArg hE (by decide) (by decide)).trans (h0.side.body.stackArg hE (by decide) (by decide)).symm)
  -- the frame
  have hwX : ∀ w ∈ loopW, w ∈ cX.words := fun w hw ↦ List.mem_append_left _ (List.mem_append_right _ hw)
  have stay : Stay c endL (staticRegs c.a s.w s.point (headG c st0.data)) st0.data st.data :=
    ⟨still_same hA0 hA rfl rfl (fun w hw ↦ List.mem_append_left _ (List.mem_append_right _ hw)) hwX fun j hj ↦ (hG j hj).trans (hG2 j hj).symm, fun b hb q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := exists_off hq
      exact kept b hb i hi⟩
  have hw16 : s.w.length = 16 := hSt.2.1.2
  have mw : (F.w, 384) ∈ staticRegs c.a s.w s.point (headG c st0.data) := by
    have : (headG c st0.data 37, 24 * s.w.length) ∈ staticRegs c.a s.w s.point (headG c st0.data) := by simp [staticRegs]
    rwa [n0.w, hw16] at this
  have mcw : (F.cw, 384) ∈ staticRegs c.a s.w s.point (headG c st0.data) := by
    have : (headG c st0.data (59 + 7 * 2), 24 * (Decompose.sideW s.w 2).length) ∈ staticRegs c.a s.w s.point (headG c st0.data) := sideRegs_mem (l := 2) (by decide) _ (by simp [sideRegs])
    rwa [(n9 2 (by decide)).2.2.1, sideW_len hSt.2.1.2] at this
  have mpub : (F.pub, 256) ∈ staticRegs c.a s.w s.point (headG c st0.data) := by
    have : (headG c st0.data 38, 16 * 2 ^ busBits) ∈ staticRegs c.a s.w s.point (headG c st0.data) := by simp [staticRegs]
    rwa [n0.pub] at this
  have moff : ∀ l < 3, (F.offs l, 8 * (sideBlks c.a l).length) ∈ staticRegs c.a s.w s.point (headG c st0.data) := fun l hl ↦ by
    have : (headG c st0.data (43 + 4 * l), 8 * ((lays c.a).getD l ⟨0, []⟩).offsets.length) ∈ staticRegs c.a s.w s.point (headG c st0.data) := sideRegs_mem hl _ (by simp [sideRegs])
    have e : ((lays c.a).getD l ⟨0, []⟩).offsets.length = (sideBlks c.a l).length := by
      obtain ⟨⟨_, -, -, h16, -⟩, -⟩ := (h0.side.words0.offs l hl).2
      exact usize_eq h16 (vec_cap (h0.side.words0.offs l hl).1).2.2.2
    rwa [n0.offs l hl, e] at this
  have mfix : ∀ b ∈ F.blocks0 c.a, b ∈ staticRegs c.a s.w s.point (headG c st0.data) := fun b hb ↦ by
    simp only [Fix.blocks0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hb
    rcases hb with (rfl | rfl) | ⟨l, hl, hb⟩
    · exact mw
    · exact mpub
    · rw [vb_of_pos (hE.side_pos hl)] at hb
      exact List.mem_singleton.mp hb ▸ moff l hl
  -- the buffers
  obtain ⟨Fs', pts, p1, p2, p3, p4, p5⟩ := hX
  have hnw : ∀ x ∈ claimsW g ++ L, NoWrap x.1 x.2 := fun x hx ↦ (hBl.2 x hx).2.1.2.1
  have hlive : ∀ x ∈ claimsW g ++ L, x.1 ≠ 0 := fun x hx ↦ (hb.call.la.2.2 x (hBl.2 x hx).2.2).2.2.1
  have hw : ∀ {o : Nat} {v : Sym}, slotW o v ∈ loopW → UsizeAt st.data.dmem (bf c.m0 o) (v.eval (cX.envAt k g st.data)).toNat := fun hx ↦ cut_usize hA rfl h17 (hwX _ hx)
  let Cs' : ClaimBufs := ⟨(g 35, (g 34).toNat), pts⟩
  have hcb : claimsW g = vb 56 Cs'.buf := by
    unfold claimsW vb
    by_cases h0 : g 34 = 0
    · rw [ite_eq_left h0, ite_eq_left (by show (g 34).toNat = 0; rw [h0]; rfl)]
    · rw [ite_eq_right h0, ite_eq_right (show ¬ (g 34).toNat = 0 from fun hx ↦ h0 (BitVec.eq_of_toNat_eq hx))]
  obtain ⟨q1, q2, q3, q4, q5⟩ := hC
  have hcap : (g 34).toNat < 2 ^ 63 ∧ g 35 ≠ 0 ∧ (g 35).toNat % 8 = 0 ∧ NoWrap (g 35) (56 * (g 34).toNat) := by
    by_cases h0 : g 34 = 0
    · rw [q5 h0, h0]
      exact ⟨by decide, by decide, by decide, by unfold NoWrap; decide⟩
    · have hm : (g 35, 56 * (g 34).toNat) ∈ claimsW g ++ L := List.mem_append_left _ (by rw [claimsW, ite_eq_right h0]; exact List.mem_singleton_self _)
      have h1 := hnw _ hm
      refine ⟨?_, hlive _ hm, p5, h1⟩
      unfold NoWrap at h1
      dsimp only at h1
      omega
  refine ⟨hA.pc, Fs', Cs', pv3, fs, cs, sp3, bytes ++ bytes3, σ, lines1, {
    body := hb.permTo ?_
    sent := hst
    walked := hwalk
    words0 := h0.side.words0.keep hE h0.side.body hb stay (by decide) mfix
    wordsP := h0.side.wordsP.keep stay (by decide)
    sides := h0.side.sides.keep stay (by decide) mw mcw
    nPub := stay.fw h0.side.nPub (by decide) (by decide)
    point := ⟨h0.side.point.1.keep (stay.eqs (by decide) (by decide)), by have := hSt.1.1; rwa [hG 55 (by unfold LoopG; decide), n0.point.1] at this⟩
    claims := ⟨⟨⟨(g 34).toNat, hw (o := 248) (v := .var 34) (by decide), ?_, ?_, q2, hcap.1, hcap.2.1, hcap.2.2.1⟩, hw (o := 248) (v := .var 34) (by decide)⟩, hcap.2.2.2, fun i hi ↦ ?_⟩
    forms := fun l hl ↦ ?_ }⟩
  · have e1 : liveB c.a g = liveB c.a (headG c st0.data) := live_congr fun i hi ↦ hG i (hi.elim id fun hi ↦ by subst hi; unfold LoopG; decide)
    rw [e1, hl0, hcb]
    have e2 : Cs'.blocks cs = vb 56 Cs'.buf ++ pointBlocks pts cs := rfl
    rw [e2]
    refine List.perm_iff_count.mpr fun b ↦ ?_
    have hp := List.perm_iff_count.mp p1 b
    simp only [noW, Fix.blocks, Fix.blocks0, List.count_append, List.count_cons, List.count_nil] at hp ⊢
    omega
  · rw [bf_off]
    exact hw (o := 256) (v := .var 35) (by decide)
  · rw [bf_off, ← q1]
    exact hw (o := 264) (v := .var 36) (by decide)
  · obtain ⟨⟨p, ⟨v, e⟩, -⟩, h24, h32⟩ := q4 i hi
    have hh := p3 i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hh
    obtain ⟨x1, rfl⟩ := vecOf_hdr v hh
    exact ⟨x1, e, h24, h32⟩
  · rw [ite_eq_left hl]
    obtain ⟨b1, b2⟩ := p2 l hl
    have hf := hF l hl
    rw [← b1] at hf b2
    have hm : ((Fs' l).buf, 432) ∈ claimsW g ++ L := List.mem_append_right _ hf.1
    have w6 : slotW (1888 + 24 * l) (.lit 6) ∈ loopW ∧ slotW (1896 + 24 * l) (.var (78 + l)) ∈ loopW ∧ slotW (1904 + 24 * l) (.lit 6) ∈ loopW := by interval_cases l <;> decide
    have u0 : UsizeAt st.data.dmem (bf c.m0 (1888 + 24 * l)) 6 := hw w6.1
    have u8 : UsizeAt st.data.dmem (bf c.m0 (1896 + 24 * l)) (g (78 + l)).toNat := hw w6.2.1
    have u16 : UsizeAt st.data.dmem (bf c.m0 (1904 + 24 * l)) 6 := hw w6.2.2
    have al : (Fs' l).buf ≠ 0 ∧ (Fs' l).buf.toNat % 8 = 0 := ⟨hlive _ hm, by have := p4 l hl; rw [← b1] at this; omega⟩
    refine formsAt_of hf ⟨⟨6, u0, ?_, ?_, le_rfl, by decide, al.1, al.2⟩, u0⟩ (hnw _ hm) b2
    · rw [bf_off, show 1888 + 24 * l + 8 = 1896 + 24 * l by omega, b1]
      exact u8
    · rw [bf_off, show 1888 + 24 * l + 16 = 1904 + 24 * l by omega]
      exact u16

/-- **The sides' loop** (directives 4805 to 5321), or a refused allocation. `s0` is the entry of `prove_balance`, `k` its code's place. -/
theorem sides_step {S0 Sw : Nat} {offS : Nat} {s0 : MachineState} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c)
    (h : AtSide c 0 F z Fs Cs pv s [] [] sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 4805)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 5321) ∧ ∃ Fs' Cs' pv' fs cs sp' bytes' σ'' lines', AtClaims c F z Fs' Cs' pv' s fs cs sp' bytes' σ'' lines' st'.data) ∨ BalanceRefused k s0 st') st := by
  have hSf : fsz ≤ c.S := by
    have hS1 : S0 + 73728 ≤ c.S := hS
    have hfz : fsz = 2464 := rfl
    omega
  exact (sides_walk hB hS hbud ho hE hp (h.loopFrom hE) hr (h.loopStart hE hSf hpc)).mono fun _ hx ↦ hx.imp_left (h.loopEnd hE hSf hpc)

end

#guard_axioms sides_step

end

end ProverAsm.Bus.X64.Balance.CutState
