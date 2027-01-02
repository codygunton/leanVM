module

public import ProverAsm.Bus.X64.Table.Small.Seg
public import ProverAsm.Bus.X64.Table.Small.Closures

/-!
# `message_small`'s calls of `array::try_from_fn`

`row_call`: from the call, whose environment is in the frame at 64, to the return, with the padded row at 248. `row_lo`, `row_hi`, `row_eq`: the same for each of the three closures.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open ProverAsm.Bus.X64.Table.Fold

@[expose] public section

/-- The bytes that the function only reads. -/
abbrev SObj (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q a : BitVec 64) (n : Nat) : Prop := Obj (cx S σ0 m0 Q [] m0.dmem) a n

/-- **The call of `try_from_fn` at the state `d`** as a stretch: its result is the frame's 192 bytes at 248. -/
def yc (S : Nat) (m0 d : MachineData) : Cx where
  m0 := d
  S := S - 1440
  fsz := 288
  R a := (d.dmem.get? a).isSome ∧ ¬ scratchRet d (S - 1440) a ∧ ¬ InRange (fB m0 + 248#64) 192 a
  O := InRange (fB m0 + 248#64) 192

/-- The scalars `f` below `n` from `A` on. -/
def Scs (d : DataMem) (A : BitVec 64) (n : Nat) (f : Nat → F192) : Prop := ∀ i < n, ∀ c < 3, WAt d A (24 * i + 8 * c) (limb (f i) c)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {bs : List (BitVec 64 × Nat)} {d : MachineData} {sp : Nat} {ws : List (Nat × BitVec 64)}

/-- What the function only reads is as at the entry. -/
theorem Run.stat (h : Run rt S σ0 m0 Q σ bs d) {a : BitVec 64} {n : Nat} (o : SObj S σ0 m0 Q a n) {i : Nat} (hi : i < n) :
    d.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
  h.same _ (o.2.2 i hi).1 (fun hs ↦ (o.2.2 i hi).2.1 (ProverAsm.Runtime.BarFix.toRet hs)) (o.2.2 i hi).2.2

theorem Run.statW (h : Run rt S σ0 m0 Q σ bs d) {a : BitVec 64} {n o : Nat} {w : BitVec 64} (ob : SObj S σ0 m0 Q a n) (ho : o + 8 ≤ n) (hw : WAt m0.dmem a o w) : WAt d.dmem a o w :=
  hw.of_agree fun t ht ↦ h.stat ob (by omega)

theorem Entry.callee (E : Entry rt S σ0 m0 Q) (hsp : rspOf d = fB m0 + BitVec.ofNat 64 0) (hS : 1728 ≤ S) {a : BitVec 64} :
    scratchRet d (S - 1440) a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 1440 + 8 := by
  have h1 := E.fbN; have h2 := E.rspB
  have e : (rspOf d).toNat = (rspOf m0).toNat - 1440 := by rw [hsp, E.fAt (by decide), Nat.add_zero]
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega), e]
  omega

omit [Kraken.Labels] in
theorem base_eq (hsp : rspOf d = fB m0 + BitVec.ofNat 64 0) : rspOf d = rspOf m0 - BitVec.ofNat 64 1440 := hsp.trans (BitVec.add_zero _)

/-- A word of the frame, byte by byte. -/
theorem Pt.wAt (E : Entry rt S σ0 m0 Q) (P : Pt rt S σ0 m0 Q σ bs sp ws d) {o o' : Nat} {v : BitVec 64} (h : fw m0 d (o + o') = v) (ho : o + o' + 8 ≤ 1448) :
    WAt d.dmem (fB m0 + BitVec.ofNat 64 o) o' v := by
  refine WAt.of (fun i hi ↦ ?_) ?_
  · have hB := E.fbN
    have e := E.fAt (o := o + o' + i) (by omega)
    have e' : fB m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 o' + BitVec.ofNat 64 i = fB m0 + BitVec.ofNat 64 (o + o' + i) := by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rw [e']
    exact P.run.kept _ (E.stack (E.fScr (by omega) (by omega)))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h

theorem Entry.dIff (E : Entry rt S σ0 m0 Q) {a : BitVec 64} : InRange (fB m0 + 248#64) 192 a ↔ (rspOf m0).toNat - 1440 + 248 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 1440 + 440 := by
  have h1 := E.fbN
  have e : (fB m0 + 248#64).toNat = _ := E.fAt (o := 248) (by decide)
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e]

theorem Pt.yGood (E : Entry rt S σ0 m0 Q) (hS : 1728 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws d) : Good (yc S m0 d) where
  stk := (P.run.rtPre (Sr := S - 1440) E (by omega) (base_eq P.rsp)).1
  al := (E.callRule P.run (base_eq P.rsp)).1
  room := show 288 ≤ S - 1440 by omega
  df := P.run.df
  reads _ hq := hq
  owns q hq := by
    have h1 := E.fbN; have h2 := E.dIff.1 hq
    exact ⟨P.run.kept _ (E.stack (E.fScr (by omega) (by omega))), fun hs ↦ by have := (E.callee P.rsp hS).1 hs; omega⟩

/-- Words of the frame for the callee. -/
theorem Pt.yFr (E : Entry rt S σ0 m0 Q) (hS : 1728 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws d) {o n : Nat} (h0 : 0 < n) (h8 : 8 ≤ o) (hn : o + n ≤ 248) :
    Obj (yc S m0 d) (fB m0 + BitVec.ofNat 64 o) n := by
  have h1 := E.fbN
  have e0 := E.fAt (o := o) (by omega)
  refine ⟨by unfold NoWrap; omega, h0, fun i hi ↦ ?_⟩
  have e := E.fAt (o := o + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e
  exact ⟨P.run.kept _ (E.stack (E.fScr (by omega) (by omega))), fun hs ↦ by have := (E.callee P.rsp hS).1 hs; omega, fun hs ↦ by have := E.dIff.1 hs; omega⟩

/-- Bytes off the stack for the callee. -/
theorem Pt.yOff (E : Entry rt S σ0 m0 Q) (hS : 1728 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws d) {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (h0 : 0 < n)
    (h : ∀ i < n, (d.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ scratchRet m0 S (a + BitVec.ofNat 64 i)) : Obj (yc S m0 d) a n := by
  have h1 := E.fbN
  have h2 := E.rspB
  refine ⟨hn, h0, fun i hi ↦ ⟨(h i hi).1, fun hs ↦ (h i hi).2 ?_, fun hs ↦ (h i hi).2 ?_⟩⟩
  · have := (E.callee P.rsp hS).1 hs
    exact (ProverX64V3Clmul.KeccakGkr.scratchRet_iff h2.1 h2.2).2 (by omega)
  · have := E.dIff.1 hs
    exact E.fScr (by omega) (by omega)

theorem Pt.ySt (E : Entry rt S σ0 m0 Q) (hS : 1728 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws d) {a : BitVec 64} {n : Nat} (o : SObj S σ0 m0 Q a n) : Obj (yc S m0 d) a n :=
  P.yOff E hS o.1 o.2.1 fun i hi ↦ ⟨P.run.kept _ (o.2.2 i hi).1, (o.2.2 i hi).2.1⟩

/-- A row of scalars off the stack for the closures. -/
theorem Pt.yRow (E : Entry rt S σ0 m0 Q) (hS : 1728 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws d) {A : BitVec 64} {n : Nat} {f : Nat → F192} (hn : NoWrap A (24 * n)) (v : Scs d.dmem A n f)
    (h : ∀ i < 24 * n, ¬ scratchRet m0 S (A + BitVec.ofNat 64 i)) : RowAt (yc S m0 d) A n f where
  val i hi c hc := WAt.off.2 (v i hi c hc)
  obj i hi := by
    refine P.yOff E hS ?_ (by decide) fun j hj ↦ ?_
    · unfold NoWrap at hn ⊢
      rw [show (off A (24 * i)).toNat = A.toNat + 24 * i from ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off hn (by omega)]
      omega
    · have e : off A (24 * i) + BitVec.ofNat 64 j = A + BitVec.ofNat 64 (24 * i + 8 * (j / 8) + j % 8) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [e]
      exact ⟨by rw [v i hi (j / 8) (by omega) (j % 8) (by omega)]; rfl, h _ (by omega)⟩

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {bs : List (BitVec 64 × Nat)} {ws ws' : List (Nat × BitVec 64)} {st : MachineState}
  {kf : Nat} {l vt : Label} {half : Nat} {f : Nat → F192}

/-- **A call of `try_from_fn`**: its environment is in the frame at 64, its result goes to the frame at 248. -/
theorem row_call (hpf : Placed fnCode kf) (E : Entry rt S σ0 m0 Q) (hS : 1728 ≤ S) (P : Pt rt S σ0 m0 Q σ bs 0 ws st.data) (hpc : st.pc = Host.addrOf (kf + 0))
    (hdi : reg st.data .rdi = fB m0 + 248#64) (hsi : reg st.data .rsi = fB m0 + 64#64) {H : BitVec 64} (wH : fw m0 st.data 64 = H) (wC : fw m0 st.data 72 = fB m0 + 48#64)
    (wV : fw m0 st.data 80 = (Kraken.label! vt).toBitVec) (oH : SObj S σ0 m0 Q H 8) (vH : WAt m0.dmem H 0 (BitVec.ofNat 64 half)) (oV : SObj S σ0 m0 Q ((Kraken.label! vt).toBitVec + 40#64) 8)
    (vV : WAt m0.dmem ((Kraken.label! vt).toBitVec + 40#64) 0 (Kraken.label! l).toBitVec) (hh : half ≤ 4) (hcl : Clo (yc S m0 st.data) l (fB m0 + 48#64) half f)
    (hk : offsOk [(0, 8), (248, 440)] (ws'.map (·.1)) = true) (hs : ∀ q ∈ ws', q ∈ ws) {R : MachineState → Prop}
    (cont : ∀ st', Pt rt S σ0 m0 Q σ bs 8 ws' st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ a, InRegions bs a → st'.data.dmem.get? a = st.data.dmem.get? a) → EsW st'.data.dmem (fB m0 + 248#64) (padF half f) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hB := E.fbN
  have hR := E.rspB
  have hD : WObj (yc S m0 st.data) (fB m0 + 248#64) 192 := by
    have e : (fB m0 + 248#64).toNat = _ := E.fAt (o := 248) (by decide)
    exact ⟨by unfold NoWrap; omega, by decide, fun i hi ↦ ProverAsm.Runtime.inRange_add hi⟩
  have o0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  have e40 : (Kraken.label! vt).toBitVec = (Kraken.label! vt).toBitVec + 40#64 - 40#64 := (BitVec.add_sub_cancel _ _).symm
  have pre : FnPre (yc S m0 st.data) (fB m0 + 248#64) (fB m0 + 64#64) H (fB m0 + 48#64) ((Kraken.label! vt).toBitVec + 40#64) l half := by
    refine ⟨P.yGood E hS, rfl, hdi, hsi, hD, P.yFr E hS (o := 64) (by decide) (by decide) (by decide), P.ySt E hS oH, P.ySt E hS oV, P.wAt E (o := 64) (o' := 0) wH (by decide),
      P.wAt E (o := 64) (o' := 8) wC (by decide), P.wAt E (o := 64) (o' := 16) (wV.trans e40) (by decide), ?_, ?_, hh⟩
    · have := (P.run.statW oH (by decide) vH).word
      rwa [o0] at this
    · have := (P.run.statW oV (by decide) vV).word
      rwa [o0] at this
  have hst : st = ⟨(yc S m0 st.data).m0, Host.addrOf (kf + 0)⟩ := by rw [← hpc]; rfl
  rw [hst]
  refine (from_fn hpf pre hcl).bind fun st' p ↦ cont st' ?_ p.pc p.regs (fun a ha ↦ p.same a fun hn ↦ ?_) p.val
  · have inS : ∀ a, (scratch st.data (S - 1440) a ∨ InRange (fB m0 + 248#64) 192 a) → scratch m0 S a ∧ (a.toNat < (rspOf m0).toNat - 1440 + 8 ∨
        ((rspOf m0).toNat - 1440 + 248 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 1440 + 440)) := fun a ha ↦ by
      rcases ha with ha | ha
      · have := (E.callee P.rsp hS).1 (ProverAsm.Runtime.BarFix.toRet ha)
        exact ⟨(ProverX64V3Clmul.KeccakGkr.scratch_iff hR.1).2 (by omega), .inl this.2⟩
      · have := E.dIff.1 ha
        exact ⟨(ProverX64V3Clmul.KeccakGkr.scratch_iff hR.1).2 (by omega), .inr this⟩
    refine ⟨P.run.writes E p.kept (p.df.trans P.run.df.symm) (p.same.mono fun a ha ↦ .inl (inS a ha).1), p.rsp.trans ?_, fun q hq ↦ ?_⟩
    · show rspOf st.data + 8#64 = _
      rw [P.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · obtain ⟨h1, h2⟩ := offsOk_at hk hq
      have h3 := h2 (0, 8) (by simp); have h4 := h2 (248, 440) (by simp)
      simp only at h3 h4
      refine (word_congr fun i hi ↦ p.same _ fun hn ↦ ?_).trans (P.wds q (hs q hq))
      have e := E.fAt (o := q.1 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e
      have := (inS _ hn).2
      omega
  · refine P.run.offStack E (.inr ha) ?_
    rcases hn with hn | hn
    · have := (E.callee P.rsp hS).1 (ProverAsm.Runtime.BarFix.toRet hn)
      exact (ProverX64V3Clmul.KeccakGkr.scratchRet_iff hR.1 hR.2).2 (by omega)
    · have := E.dIff.1 hn
      exact E.fScr (by omega) (by omega)

end

end ProverAsm.Bus.X64.Table.Small
