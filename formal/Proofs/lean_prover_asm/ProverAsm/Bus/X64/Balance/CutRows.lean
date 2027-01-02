module

public import ProverAsm.Bus.X64.Balance.Kept
import ProverAsm.Heavy

/-!
# The cuts of `leaf::prove_balance` give the rows

The states of `CutState.lean` at the three places that the rows C8.02, C8.06 and C8.07 name have all that the rows promise there: `AtProducts.row` at the call of `prove_products_with`, `AtClaims.row` at the end of
the loop over the sides, `AtReturn.row` at the return. So a run from the entry to one of these states proves the row.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Bus.X64.Balance.Decompose (push sideBlks sideLay sideBeta forms0 sidesRun)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim)

public section

/-! ## The parts -/

/-- A buffer in the list is a held block. -/
theorem held_vb {own : List (BitVec 64 × Nat)} {n len : Nat} {b : BitVec 64 × Nat} (h : ∀ x ∈ vb n b, x ∈ own) (hl : len ≤ b.2) : Held own b.1 (n * len) := by
  by_cases h0 : b.2 = 0
  · exact .inl (by rw [show len = 0 by omega, Nat.mul_zero])
  · exact .inr ⟨(b.1, n * b.2), h _ (by rw [vb, ite_eq_right h0]; exact List.mem_singleton_self _), rfl, Nat.mul_le_mul_left _ hl⟩

theorem VecOf.le {d : DataMem} {a : BitVec 64} {b : BitVec 64 × Nat} {len : Nat} (h : VecOf d a b len) : len ≤ b.2 := by
  obtain ⟨⟨cap, hc, -, -, hl, -⟩, hb⟩ := h
  exact ProverAsm.Contract.Layout.usize_unique hc hb ▸ hl

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData}

omit [Kraken.Labels] in
/-- A word of the frame where the code pushed a register. -/
theorem bf_push {m0 : MachineData} {o : Nat} {n : BitVec 64} (h : 2456#64 - BitVec.ofNat 64 o = n) : bf m0 o = rspOf m0 - n := by rw [bf, sub_add, h]

/-- A cut keeps what the rows' cuts keep. -/
theorem Body.row (hE : AtEntry c) {δ : Nat} (h : Body c σ' lines own δ m) (ho : ∀ b ∈ c.a.ps.heap.blocks, b ∈ c.a.ps.proofBlock ∨ b ∈ own) :
    BalanceKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 σ' lines own δ m where
  rsp := by rw [h.call.rsp, bf_push (o := 0) (n := 2456#64) (by decide), sub_sub, ← BitVec.ofNat_add]
  df := h.call.df
  saved := by
    rw [bf_push (o := 2408) (n := 48#64) rfl, bf_push (o := 2416) (n := 40#64) rfl, bf_push (o := 2424) (n := 32#64) rfl, bf_push (o := 2432) (n := 24#64) rfl, bf_push (o := 2440) (n := 16#64) rfl,
      bf_push (o := 2448) (n := 8#64) rfl]
    exact h.call.saved
  ret := h.call.ret
  run := h.runProof hE ho
  inTask := h.call.inTask
  hole := h.hole
  mem := fun q hq ↦ h.call.mem q fun hx ↦ hq (hx.imp_right fun hx ↦ hx.imp_right fun ⟨r, hr, hin⟩ ↦ ⟨r, List.mem_cons_of_mem _ hr, hin⟩)
  own := h.call.own
  inputs := fun _ hq ↦ h.inputs hE hq

omit [Kraken.Labels] in
/-- The `ProverState`'s blocks with another proof: the old proof's, or held. -/
theorem psBlocks_or {pv : VecHdr} {own : List (BitVec 64 × Nat)} (h : ∀ b ∈ psBlocks c pv, b ∈ own) : ∀ b ∈ c.a.ps.heap.blocks, b ∈ c.a.ps.proofBlock ∨ b ∈ own := fun b hb ↦ by
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact .inl hb
    · exact .inr (h b (List.mem_append_left _ (List.mem_append_right _ hb)))
  · exact .inr (h b (List.mem_append_right _ hb))

omit [Kraken.Labels] in
theorem psBlocks_proof {pv : VecHdr} : ∀ b ∈ pv.block 1, b ∈ psBlocks c pv := fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)

end

theorem Sent.row {c : Call} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {σ' : RtState} {m : MachineData} {own : List (BitVec 64 × Nat)} (h : Sent c pv sp bytes σ' m) (ho : ∀ b ∈ pv.block 1, b ∈ own) :
    TranscriptNow own σ' m.dmem (balancePs c.m0) c.a.ps sp bytes := ⟨h.1, pv, h.2, ho⟩

theorem SidesOk.row {c : Call} {F : Fix} {s : BusState} {m : MachineData} {own : List (BitVec 64 × Nat)} (h : SidesOk c F s.w s.beta m) (ho : (F.w, 384) ∈ own) : DrawsHeld own c.m0 s m := by
  obtain ⟨-, -, hw, hl⟩ := h.weights 0 (by decide)
  have hl : s.w.length = 16 := hl
  exact ⟨⟨F.w, h.wPtr, hw, hl, .inr ⟨_, ho, rfl, by rw [hl]⟩⟩, h.betas 0 (by decide)⟩

theorem ClaimsAt.row {d : DataMem} {p : BitVec 64} {B : ClaimBufs} {cs : List ColumnClaim} {own : List (BitVec 64 × Nat)} (h : ClaimsAt d p B cs) (ho : ∀ b ∈ B.blocks cs, b ∈ own) : ClaimsHeld own d p cs := by
  refine ⟨B.buf.1, h.1.1, held_vb (fun x hx ↦ ho x (List.mem_append_left _ hx)) h.1.le, fun i hi ↦ ?_⟩
  obtain ⟨hv, he, hc, hx⟩ := h.2.2 i hi
  refine ⟨⟨⟨_, hv.1, he⟩, hc, hx⟩, _, ⟨hv.1, he⟩, held_vb (b := (B.points i, cs[i].point.length)) (fun x hx ↦ ho x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩))) (Nat.le_refl _)⟩
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem FormsAt.row {d : DataMem} {p : BitVec 64} {B : FormBufs} {fs : Array BusForm} {own : List (BitVec 64 × Nat)} (h : FormsAt d p B fs) (ho : ∀ b ∈ B.blocks, b ∈ own) : FormsHeld own d p fs := by
  obtain ⟨hv, -, h6, ht⟩ := h
  refine ⟨B.buf, h6 ▸ hv.1, .inr ⟨_, ho _ List.mem_cons_self, rfl, by rw [h6]⟩, fun t h ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := ht t h
  have hin : ∀ x ∈ vb 24 (B.coeffs t) ++ vb 40 (B.prods t), x ∈ own := fun x hx ↦ ho x (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr (h6 ▸ h), hx⟩))
  have a1' : VecAt d (off B.buf (72 * t)) (B.coeffs t).1 fs[t].coeffs.toList.length := by rw [Array.length_toList]; exact a1.1
  exact ⟨⟨⟨_, a1', a2⟩, ⟨_, a3.1, a4⟩, a5⟩,
    ⟨_, ⟨a1', a2⟩, held_vb (fun x hx ↦ hin x (List.mem_append_left _ hx)) (by rw [Array.length_toList]; exact a1.le)⟩,
    _, (show off B.buf (72 * t + 24) = off (off B.buf (72 * t)) 24 by simp only [off, BitVec.ofNat_add, BitVec.add_assoc]) ▸ a3.1, held_vb (fun x hx ↦ hin x (List.mem_append_right _ hx)) a3.le⟩

theorem formBlocks_mem {Fs : Nat → FormBufs} {n l : Nat} (hl : l < n) : ∀ b ∈ (Fs l).blocks, b ∈ formBlocks Fs n := fun _ hb ↦ List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, hb⟩

/-! ## The specification's run -/

theorem bind_congr {α β : Type} {p : Script α} {f g : α → Script β} (h : ∀ x, f x = g x) : p.bind f = p.bind g := by rw [funext h]

/-- **After three sides the specification has sent the framework's five values**, and the forms and the claims are those that the bus hands on. -/
theorem sidesAt_three (a : BalanceArgs) : sidesAt a 3 = (busAt a.L a.colsA 2).bind fun s ↦ .ret (s, (busProofOf a s).forms, (busProofOf a s).claims) := by
  have h : busAt a.L a.colsA 2 = (busAt a.L a.colsA 1).bind (busStep a.L a.colsA 1) := by rw [busAt]
  rw [sidesAt, h, script_bind_assoc]
  refine bind_congr fun s ↦ ?_
  rw [sidesRun_eq]
  simp only [busStep, script_bind_assoc, script_ret_bind]

theorem run_ret {α β : Type} {p : Script α} {f : α → β} {sp sp' : Sponge} {y : β} {bytes : List UInt8} (h : transcriptRun (p.bind fun x ↦ .ret (f x)) sp = some (y, sp', bytes)) :
    ∃ x, transcriptRun p sp = some (x, sp', bytes) ∧ y = f x := by
  rw [transcriptRun_bind] at h
  cases hp : transcriptRun p sp with
  | none => rw [hp] at h; cases h
  | some r =>
    obtain ⟨x, sp1, b1⟩ := r
    rw [hp] at h
    simp only [Option.bind_some, transcriptRun, Option.map_some, List.append_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨x, rfl, rfl⟩

/-! ## The rows -/

/-- **The state at the products' entry is C8.02's cut.** -/
theorem AtProducts.row [Host] {k : Nat} {c : Call} (hE : AtEntry c) {F : Fix} {g : ProductsArgs} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st : MachineState} (h : AtProducts k c F g s sp σ' lines st) :
    st.pc = Kraken.label! proveProductsLabel ∧ retOf st.data = Host.addrOf (k + 3467) ∧
      ∃ σ' lines own s sp g, BalanceKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 σ' lines own 8 st.data ∧
        transcriptRun (busAt c.a.L c.a.colsA 0) c.a.ps.sponge = some (s, sp, []) ∧ TranscriptNow own σ' st.data.dmem (balancePs c.m0) c.a.ps sp [] ∧ DrawsHeld own c.m0 s st.data ∧
        ProductsCall c.rt (c.S - 2464) σ' c.T c.pool c.wp c.tb c.cell { c.sc with lines := lines } g st.data ∧
        g.D = busDepth c.a.L ∧ 0 < g.D ∧ g.P = sideLeaves c.a.L c.a.colsA s.w s.beta ∧ (∀ b ∈ g.taken, b ∈ own) ∧
        reg st.data .rdx = balancePs c.m0 ∧ g.ps.sponge = sp ∧ g.ps.proof = c.a.ps.proof ∧ g.ps.openings = c.a.ps.openings ∧
        ∃ o, o + 96 ≤ 2408 ∧ reg st.data .rdi = bf c.m0 o :=
  ⟨h.pc, h.back, σ', lines, _, s, sp, g, h.body.row hE fun _ hb ↦ .inr (List.mem_append_left _ (List.mem_append_left _ hb)), h.drawn, h.sent.row fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ (psBlocks_proof (c := c) b hb)),
    h.sides.row (by simp [Fix.blocks, Fix.blocks0]), h.call, h.depth.1, h.depth.2, h.leaves, fun _ hb ↦ List.mem_append_right _ hb, h.rdx, by rw [h.ps], by rw [h.ps], by rw [h.ps], 1392, by decide, h.rdi⟩

/-- **The state at the end of the loop over the sides is C8.06's cut.** -/
theorem AtClaims.row [Kraken.Labels] {c : Call} (hE : AtEntry c) {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {fs : List (Array BusForm)} {cs : List ColumnClaim} {sp : Sponge}
    {bytes : List UInt8} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} (h : AtClaims c F z Fs Cs pv s fs cs sp bytes σ' lines m) :
    ∃ σ' lines own s sp bytes, BalanceKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a c.m0 σ' lines own 0 m ∧
      transcriptRun (busAt c.a.L c.a.colsA 2) c.a.ps.sponge = some (s, sp, bytes) ∧ TranscriptNow own σ' m.dmem (balancePs c.m0) c.a.ps sp bytes ∧ DrawsHeld own c.m0 s m ∧
      VecHeld own m.dmem (bf c.m0 1392) s.point ∧ ClaimsHeld own m.dmem (bf c.m0 248) (busProofOf c.a s).claims ∧
      ∀ l < 3, FormsHeld own m.dmem (bf c.m0 (1888 + 24 * l)) (sideForms c.a s l) := by
  have hw := h.walked
  rw [sidesAt_three] at hw
  obtain ⟨x, hx, he⟩ := run_ret hw
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨σ', lines, psBlocks c pv ++ F.blocks c.a ++ vb 24 z ++ formBlocks Fs 3 ++ Cs.blocks (busProofOf c.a s).claims, s, sp, bytes, h.body.row hE (psBlocks_or fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))), hx, h.sent.row fun _ hb ↦ ?_, h.sides.row ?_, ⟨z.1, ⟨h.point.1.1, h.point.2⟩, held_vb (fun _ hb ↦ ?_) h.point.1.le⟩, h.claims.row fun _ hb ↦ ?_, fun l hl ↦ ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (psBlocks_proof _ hb))))
  · simp [Fix.blocks, Fix.blocks0]
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  · exact List.mem_append_right _ hb
  · have hf := h.forms l hl
    rw [ite_eq_left hl] at hf
    have e : (busProofOf c.a s).forms.getD l #[] = sideForms c.a s l := by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl
    rw [e] at hf
    exact hf.row fun _ hb ↦ List.mem_append_left _ (List.mem_append_right _ (formBlocks_mem hl _ hb))

/-- The claims' `Vec` holds its whole block. -/
theorem ClaimsAt.own {d : DataMem} {p : BitVec 64} {B : ClaimBufs} {cs : List ColumnClaim} {own : List (BitVec 64 × Nat)} (h : ClaimsAt d p B cs) (ho : ∀ b ∈ vb 56 B.buf, b ∈ own) : VecOwn own d 56 p := by
  obtain ⟨⟨⟨_, -, h8, -⟩, h0⟩, -⟩ := h
  refine ⟨B.buf.1, B.buf.2, h0, h8, ?_⟩
  by_cases hz : B.buf.2 = 0
  · exact .inl hz
  · exact .inr (ho _ (by rw [vb, ite_eq_right hz]; exact List.mem_singleton_self _))

/-- **The state at the return is C8.07's cut.** -/
theorem AtReturn.row [Kraken.Labels] {c : Call} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8} {σ' : RtState} {st : MachineState}
    (h : AtReturn c z Fs Cs pv s sp bytes σ' st) :
    ∃ σ' own s sp bytes, Back c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock ((reg c.m0 .rdi, 120) :: c.a.ps.regions (balancePs c.m0)) c.m0 σ' own st ∧
      transcriptRun (busAt c.a.L c.a.colsA 3) c.a.ps.sponge = some (s, sp, bytes) ∧ TranscriptNow own σ' st.data.dmem (balancePs c.m0) c.a.ps sp bytes ∧
      ClaimsHeld own st.data.dmem (reg c.m0 .rdi) (busProofOf c.a s).claims ∧ VecHeld own st.data.dmem (off (reg c.m0 .rdi) 24) s.point ∧
      (∀ l < 3, FormsHeld own st.data.dmem (off (reg c.m0 .rdi) (48 + 24 * l)) (sideForms c.a s l)) ∧ VecOwn own st.data.dmem 56 (reg c.m0 .rdi) := by
  refine ⟨σ', _, s, sp, bytes, h.back, h.walked, h.sent.row fun _ hb ↦ ?_, h.claims.row fun _ hb ↦ ?_, ⟨z.1, ⟨h.point.1.1, h.point.2⟩, held_vb (fun _ hb ↦ ?_) h.point.1.le⟩, fun l hl ↦ (h.forms l hl).row fun _ hb ↦ ?_, h.claims.own fun _ hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
  · exact List.mem_append_right _ hb
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  · exact List.mem_append_left _ (List.mem_append_right _ (formBlocks_mem hl _ hb))

/-- **The end of the share's loop leads to the specification's last state**: after four rounds only the last slot's value is to be sent. -/
theorem shareAt_four (a : BalanceArgs) : busAt a.L a.colsA 3 = (shareAt a 4).bind fun x ↦ (Script.sendE (x.2.2.getD 0 0)).bind fun _ ↦ .ret x.1 := by
  have h : busAt a.L a.colsA 3 = (busAt a.L a.colsA 2).bind (busStep a.L a.colsA 2) := by rw [busAt]
  rw [shareAt, h, script_bind_assoc]
  refine bind_congr fun s ↦ ?_
  simp only [busStep, LeanVM.Prover.bytecodeShareA, script_bind_assoc, script_ret_bind]
  rfl

#guard_axioms AtProducts.row
#guard_axioms AtClaims.row
#guard_axioms AtReturn.row
#guard_axioms shareAt_four

end

end ProverAsm.Bus.X64.Balance.CutState
