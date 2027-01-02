module

public import ProverAsm.Bus.X64.Sort.MainB.Enter
public import ProverAsm.Contract.Sort.Specs
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockVec3
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockVec3
import ProverAsm.Heavy

/-!
# `driftsort_main<&LeafBlock>` sorts

`main_at`: of 21 to 256 words, it sorts them, by their blocks' keys and equal keys by address, over its stack alone: the scratch of 512 words in its frame is enough, so it calls neither `malloc` nor `free`. It asks for the eager mode of `drift::sort` up to 64 words.
-/

namespace ProverAsm.Bus.X64.Sort.MainB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB ProverAsm.Bus.X64.Sort.DriftB ProverAsm.Bus.X64.Sort.QsB
open ProverAsm.Contract.Sort (driftsortBlocksLabel)
open ProverX64V3Clmul.Bus.LeafLeafBlockVec3

@[expose] public section

def rsIn : List Rg := [{ c := 519, al := [(.reg .rsp, 4144), ((.bin .sub .W64 (.reg .rsp) (.lit 8)), 4136), ((.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)), 4128), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)), 4120), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 4112), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 4104), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 4096)) (.lit 8)), 0)] }]
def rsOut : List Rg := [{ c := 519, al := [(.reg .rsp, 8), ((.bin .add .W64 (.lit 4096) (.reg .rsp)), 4104), ((.bin .add .W64 (.bin .add .W64 (.lit 4096) (.reg .rsp)) (.lit 8)), 4112), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 4096) (.reg .rsp)) (.lit 8)) (.lit 8)), 4120), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 4096) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)), 4128), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 4096) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 4136), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 4096) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 4144)] }]

/-- A block's key, read in the memory `d`. -/
def keyOf (d : DataMem) (p : BitVec 64) : BitVec 64 := Cells.word d (p + BitVec.ofNat 64 32)

end

public section

sym_walk wIn := run code jumpTargets [21] 0 (S0 rsIn)
sym_walk wOut := run code jumpTargets [54] 52 (S0 rsOut)

variable [Host] {rt : Runtime} {k S Sd n : Nat} {R v got : BitVec 64} {P : List (BitVec 64)} {m : MachineData}

omit [Host] in
theorem mZ_apart {x : BitVec 64} (hS : S ≤ R.toNat) (hn : v.toNat + 8 * n < 2 ^ 64) (h1 : x.toNat + 8 ≤ 2 ^ 64) (h2 : x.toNat + 8 ≤ R.toNat - S ∨ R.toNat + 8 ≤ x.toNat) (h3 : Apart v (8 * n) x 8) {i : Nat} (hi : i < 8) : ¬(mZ S R v got n).W (x + BitVec.ofNat 64 i) := by
  have e : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_ofNat _ _ (by omega)
  rintro (h | h | h)
  · have h := (inRange_iff (show v.toNat + 8 * n ≤ 2 ^ 64 by omega)).mp h
    unfold Apart at h3; omega
  · have h : (x + BitVec.ofNat 64 i - 0#64).toNat < 8 * 0 := h
    omega
  · have h4 : R.toNat - S ≤ (x + BitVec.ofNat 64 i).toNat := h.1
    have h5 : (x + BitVec.ofNat 64 i).toNat < R.toNat + 8 := h.2
    omega

set_option maxHeartbeats 4000000 in
/-- **`driftsort_main` sorts the words.** -/
theorem main_at (hp : Placed code k) (hd : ∀ E, DrAt rt Sd E) (hS : Sd + 4144 ≤ S) (hn : 21 ≤ n ∧ n ≤ 256) (pl : Place S (rspOf m) (reg m .rdi) got n P) (hgot : got = (Kraken.label! "memcpy@GOTPCREL").toBitVec) (hrsi : reg m .rsi = BitVec.ofNat 64 n) (hdf : m.df = false)
    (hstk : ∀ p : BitVec 64, (rspOf m).toNat - S ≤ p.toNat → p.toNat < (rspOf m).toNat + 8 → (m.dmem.get? p).isSome) (hvm : ∀ i < 8 * n, (m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)).isSome) (hgm : ∀ i < 8, (m.dmem.get? (got + BitVec.ofNat 64 i)).isSome)
    (hgw : Cells.word m.dmem got = (Kraken.label! "memcpy").toBitVec) (hpm : ∀ p ∈ P, ∀ i < 8, (m.dmem.get? (p + BitVec.ofNat 64 32 + BitVec.ofNat 64 i)).isSome) (hdata : rt.DataOk (mZ S (rspOf m) (reg m .rdi) got n).W m.dmem)
    (hP : ∀ i < n, Cells.word m.dmem (reg m .rdi + BitVec.ofNat 64 (8 * i)) ∈ P) (hst : Stb (keyOf m.dmem) ((List.range n).map fun i ↦ Cells.word m.dmem (reg m .rdi + BitVec.ofNat 64 (8 * i)))) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ ∃ D, Rel (mZ S (rspOf m) (reg m .rdi) got n) D m st.data ∧ (∀ i < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) = m.dmem.get? (rspOf m + BitVec.ofNat 64 i)) ∧ D.r .rsp = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → D.r r = m.regs.get64 r) ∧
      (seg D.M .v 0 n).Perm ((List.range n).map fun i ↦ Cells.word m.dmem (reg m .rdi + BitVec.ofNat 64 (8 * i))) ∧ Srt (keyOf m.dmem) (seg D.M .v 0 n)) ⟨m, Kraken.label! driftsortBlocksLabel⟩ := by
  have hl : Kraken.label! driftsortBlocksLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  have hZ := mZ_ok pl (by omega)
  have hY := mY_ok pl (by omega)
  have p1 := pl.hS; have p2 := pl.hR; have p3 := pl.al; have p4 := pl.hv
  have eR : m.regs.get64 .rsp = rspOf m := rfl
  have ev : m.regs.get64 .rdi = reg m .rdi := rfl
  have es : m.regs.get64 .rsi = BitVec.ofNat 64 n := hrsi
  generalize rspOf m = R at *
  generalize reg m .rdi = v at *
  have efb : (mZ S R v got n).fb = R - 4144#64 := rfl
  have tfb : (R - 4144#64).toNat = R.toNat - 4144 := sub_nat (by omega)
  have fm : ∀ o i, o + i < 4152 → (m.dmem.get? (R - 4144#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := fun o i h ↦ by
    have e : (R - 4144#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = R.toNat - 4144 + (o + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), tfb]
    exact hstk _ (by omega) (by omega)
  obtain ⟨A, hA, aR, aM⟩ := Rel.make (Y := mZ S R v got n) (m0 := m) hdf (fun _ _ ↦ rfl) (fun _ h ↦ h) fun l hl i hi ↦ by
    cases l with
    | v j =>
      have hl : j + 1 ≤ n := hl
      show (m.dmem.get? (v + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hvm _ (by have : i < 8 := hi; omega)
    | b j => exact absurd hl (Nat.not_succ_le_zero _)
    | f o => exact fm o i (by have h1 : o + 8 * 1 ≤ 4152 := hl.2.1; have : i < 8 := hi; omega)
    | f4 o => exact absurd (show 4152 + 4 ≤ 4152 from hl.2.2.1) (by decide)
    | f1 o => exact absurd (show o + 1 ≤ 0 from hl.2) (Nat.not_succ_le_zero _)
    | k p => cases hl.2
    | a => cases hl.2
    | g => exact hgm i hi
  have av : ∀ i, A.M (.v i) = Cells.word m.dmem (v + BitVec.ofNat 64 (8 * i)) := fun i ↦ aM (.v i) rfl
  have aret : Int64.ofBitVec (A.M (.f 4144)) = retOf m := by
    rw [aM (.f 4144) rfl, show (mZ S R v got n).addr (.f 4144) = rspOf m from (BitVec.sub_add_cancel _ _).trans eR.symm]
    refine (ret_eq fun i hi ↦ ?_).symm
    have := fm 4144 i (by omega)
    rwa [show R - 4144#64 + BitVec.ofNat 64 4144 = rspOf m from (BitVec.sub_add_cancel _ _).trans eR.symm] at this
  refine go (ri := 52) (A := A.ret (k + 52)) (ls := [.f 0]) hp wIn (by decide +kernel) hZ rfl (hA.ret _) hl ?_ ?_ ?_ ?_
  · simp only [rsIn, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and]; exact ⟨⟨by decide, .inr trivial⟩, by show 0 + 8 * 519 ≤ 4152; omega, .inr (Nat.le_refl _), .inl (by show 0 + 8 * 519 ≤ 4152; omega)⟩
  · simp [rsIn, ApAll, ApOne]
  · simp only [rsIn, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, efb, aR, eR]
    all_goals adz
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st1 hR1 hc1 hs1
    cells [Abs.ret, aR, es, BitVec.toNat_ofNat] at hc1
    generalize hC : Cells.next _ _ _ = C at hR1
  rotate_left
  · -- at most 256 words: no `malloc`
    refine absurd ?_ hc1
    have h2 : bop .shr .W64 (BitVec.ofNat 64 n) 1#64 = BitVec.ofNat 64 (n / 2) := shr_nat (j := 1) (by omega) (by decide)
    have h3 : BitVec.ofNat 64 n - BitVec.ofNat 64 (n / 2) = BitVec.ofNat 64 (n - n / 2) := by adr
    rw [h2, h3, ite_eq_left (show n % 2 ^ 64 < 1000000 % 2 ^ 64 by omega)]
    split <;> (rw [BitVec.toNat_ofNat]; omega)
  have c15 : (C.r .r15).toNat < 513 := by rw [← hC]; states; cells [Abs.ret, aR, es, BitVec.toNat_ofNat]; exact hc1
  have csp : C.r .rsp = R - 4144#64 := by rw [← hC]; states; cells [Abs.ret, aR, eR]; adz
  have cM : ∀ x, (∀ o < 4144, x ≠ .f o) → C.M x = A.M x := fun x hx ↦ by rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceLT, hx]
  have cs : C.M (.f 4136) = m.regs.get64 .r15 ∧ C.M (.f 4128) = m.regs.get64 .r14 ∧ C.M (.f 4120) = m.regs.get64 .r13 ∧ C.M (.f 4112) = m.regs.get64 .r12 ∧ C.M (.f 4104) = m.regs.get64 .rbx := by
    and_intros <;> (rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceLT, Nat.reduceEqDiff, aR])
  have cbp : C.r .rbp = m.regs.get64 .rbp := by rw [← hC]; states; cells [Abs.ret, aR]
  have cv : ∀ i, C.M (.v i) = Cells.word m.dmem (v + BitVec.ofNat 64 (8 * i)) := fun i ↦ (cM _ (by simp)).trans (av i)
  -- the callee's state
  have stk1 : ∀ p : BitVec 64, R.toNat - S ≤ p.toNat → p.toNat < R.toNat + 8 → (st1.data.dmem.get? p).isSome := fun p h1 h2 ↦ hR1.kept p (hstk p h1 h2)
  have eb : (R - 4136#64).toNat = R.toNat - 4136 := sub_nat (by omega)
  obtain ⟨A1, hA1, r1, M1⟩ := Rel.make (Y := mY S R v got n P) (m0 := st1.data) hR1.df (fun _ _ ↦ rfl) (fun _ h ↦ h) fun l hl i hi ↦ by
    cases l with
    | v j =>
      have hl : j + 1 ≤ n := hl
      show (st1.data.dmem.get? (v + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hR1.kept _ (hvm _ (by have : i < 8 := hi; omega))
    | b j =>
      have hl : j + 1 ≤ 512 := hl
      have hi : i < 8 := hi
      show (st1.data.dmem.get? (R - 4136#64 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i)).isSome
      have e : (R - 4136#64 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = R.toNat - 4136 + (8 * j + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), eb]
      exact stk1 _ (by omega) (by omega)
    | f o =>
      have h1 : o + 8 * 1 ≤ 8 := hl.2.1
      have hi : i < 8 := hi
      show (st1.data.dmem.get? (R - 4144#64 - BitVec.ofNat 64 0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome
      rw [show R - 4144#64 - BitVec.ofNat 64 0 = R - 4144#64 from BitVec.sub_zero _]
      exact hR1.kept _ (fm o i (by omega))
    | f4 o => exact absurd (show 8 + 4 ≤ 8 from hl.2.2.1) (by decide)
    | f1 o => exact absurd (show o + 1 ≤ 0 from hl.2) (Nat.not_succ_le_zero _)
    | k p => exact hR1.kept _ (hpm p hl.2 i hi)
    | a => cases hl.2
    | g => exact hR1.kept _ (hgm i hi)
  have rsp1 : A1.r .rsp = R - 4144#64 := ((r1 _).trans (hR1.regs _)).trans csp
  have rr : ∀ r, A1.r r = C.r r := fun r ↦ (r1 r).trans (hR1.regs r)
  have v1 : ∀ i < n, A1.M (.v i) = Cells.word m.dmem (v + BitVec.ofNat 64 (8 * i)) := fun i hi ↦ ((M1 (.v i) rfl).trans (hR1.word_eq (l := .v i) (show i + 1 ≤ n by omega) rfl)).trans (cv i)
  have k1 : ∀ p ∈ P, A1.M (.k p) = keyOf m.dmem p := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := pl.hk p hp
    exact (M1 (.k p) rfl).trans (word_congr fun i hi ↦ hR1.same _ (mZ_apart pl.hS pl.hv h1 h2 h3 hi))
  have g1 : A1.M .g = (Kraken.label! "memcpy").toBitVec := ((M1 .g rfl).trans (hR1.word_eq (l := .g) rfl rfl)).trans ((cM _ (by simp)).trans ((aM .g rfl).trans hgw))
  have pre : FnPre rt Sd (mY S R v got n P) A1 st1.data := by
    refine ⟨?_, hA1, by rw [rsp1]; rfl, g1⟩
    rw [rsp1]
    refine ⟨hY, rfl, by show R.toNat - S + Sd ≤ _; omega, fun p h1 h2 ↦ stk1 p h1 (by have : p.toNat < (R - 4144#64).toNat + 8 := h2; omega), by omega, fun p x hx ↦ ?_, hgot⟩
    have := hdata p x hx
    exact ⟨(hR1.same p this.2).trans this.1, fun h ↦ this.2 (mY_sub pl (by omega) h)⟩
  have seg1 : seg A1.M .v 0 n = (List.range n).map fun i ↦ Cells.word m.dmem (v + BitVec.ofNat 64 (8 * i)) := List.map_congr_left fun i hi ↦ by rw [Nat.zero_add]; exact v1 i (List.mem_range.mp hi)
  refine hd (decide (n ≤ 64)) _ A1 (keyOf m.dmem) 0 n st1 _ pre ⟨hn.1, hn.2, by show 0 + n ≤ n; omega, by show n + 16 ≤ 512; omega, fun i hi ↦ by rw [Nat.zero_add, v1 i hi]; exact hP i hi, k1, by rw [seg1]; exact hst, ?_, ?_, ?_, ?_, ?_⟩ hs1.1 fun A' st2 post sd ↦ ?_
  · rw [rr, ← hC]; states; cells [Abs.ret, aR, ev]; exact (BitVec.add_zero _).symm
  · rw [rr, ← hC]; states; cells [Abs.ret, aR, es]
  · rw [rr, ← hC]; states; cells [Abs.ret, aR, eR]; show _ = R - 4136#64; adz
  · rw [rr, ← hC]; states; cells [Abs.ret]; rfl
  · rw [rr, ← hC]; states; cells [Abs.ret, aR, es, BitVec.toNat_ofNat]
    by_cases h : n ≤ 64
    · rw [ite_eq_left (by omega), decide_eq_true h]; decide
    · rw [ite_eq_right (by omega), decide_eq_false h]; decide
  -- after the return
  obtain ⟨A2, hA2, r2, w2, o2⟩ := hR1.back post.rel.df (fun p hp ↦ post.rel.same p fun h ↦ hp (mY_sub pl (by omega) h)) post.rel.kept
  have rr2 : ∀ r, A2.r r = A'.r r := fun r ↦ (r2 r).trans (post.rel.regs r)
  have sp2 : A2.r .rsp = (mZ S R v got n).fb + 8#64 := by rw [rr2, post.rsp, rsp1]; rfl
  have f2 : ∀ o, o % 8 = 0 → 4104 ≤ o → o ≤ 4144 → A2.M (.f o) = C.M (.f o) := fun o h1 h2 h3 ↦ o2 (.f o) ⟨h1, by show o + 8 * 1 ≤ 4152; omega, .inr (Nat.zero_le _), .inl (by show o + 8 * 1 ≤ 4152; omega)⟩ fun i hi ↦ post.rel.same _ fun h ↦ by
    have hi : i < 8 := hi
    have e : ((mZ S R v got n).addr (.f o) + BitVec.ofNat 64 i).toNat = R.toNat - 4144 + (o + i) := by
      show (R - 4144#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), tfb]
    have p5 := pl.sv
    rcases h with h | h | h
    · have h := (inRange_iff (show v.toNat + 8 * n ≤ 2 ^ 64 by omega)).mp h; omega
    · have h := (inRange_iff (show (R - 4136#64).toNat + 8 * 512 ≤ 2 ^ 64 by omega)).mp h; omega
    · have h : _ < (R - 4144#64).toNat + 8 := h.2; omega
  have sv : ∀ r, calleeSaved r = true → A2.r r = C.r r := fun r hr ↦ (rr2 r).trans ((post.saved r hr).trans (rr r))
  have pc2 : st2.pc = Host.addrOf (k + 52) := post.pc.trans hs1.2
  have s2 : seg A2.M .v 0 n = seg A'.M .v 0 n := seg_congr fun i hi ↦ (w2 (.v (0 + i)) (show 0 + i + 1 ≤ n by omega) rfl).trans (post.rel.word_eq (l := .v (0 + i)) (show 0 + i + 1 ≤ n by omega) rfl)
  refine go (ri := 0) (A := A2.ret (k + 0)) (ls := [.f 0]) hp wOut (by decide +kernel) hZ rfl (hA2.ret _) pc2 ?_ ?_ ?_ ?_
  · simp only [rsOut, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and]; exact ⟨⟨by decide, .inr trivial⟩, by show 0 + 8 * 519 ≤ 4152; omega, .inr (Nat.le_refl _), .inl (by show 0 + 8 * 519 ≤ 4152; omega)⟩
  · simp [rsOut, ApAll, ApOne]
  · simp only [rsOut, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, sp2]
    all_goals (try rw [BitVec.add_comm 4096#64]); adi
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st3 hR3 hc3 hs3
    cells [Abs.ret, sv .r15 rfl, Nat.reduceMul] at hc3 hs3
  · generalize hG : Cells.next _ _ _ = G at hR3
    have gM : ∀ x, G.M x = A2.M x := fun x ↦ by rw [← hG]; states; cells [Abs.ret]
    obtain ⟨s1, s2', s3, s4, s5⟩ := cs
    have gs : seg G.M .v 0 n = seg A'.M .v 0 n := (seg_congr fun i _ ↦ gM _).trans s2
    have fret : G.M (.f 4144) = A.M (.f 4144) := ((gM _).trans (f2 4144 rfl (by decide) (by decide))).trans (cM _ (by simp only [ne_eq, Loc.f.injEq]; omega))
    have okr : (mZ S R v got n).OkR (.f 4144) 1 := ⟨rfl, Nat.le_refl _, .inr (Nat.zero_le _), .inl (Nat.le_refl _)⟩
    have ar : (mZ S R v got n).addr (.f 4144) = R := BitVec.sub_add_cancel _ _
    refine .done _ ⟨?_, G, hR3, fun i hi ↦ ?_, ?_, fun r hr ↦ ?_, by rw [gs, ← seg1]; exact sd.perm, by rw [gs]; exact sd.srt⟩
    · rw [← aret, ← fret, gM]; exact hs3
    · have h1 := hR3.mem _ okr i hi
      have h2 := hA.mem _ okr i hi
      rw [ar] at h1 h2
      rw [h1, h2, fret]
    · rw [← hG]; states; cells [Abs.ret, sp2, efb]; (try rw [BitVec.add_comm 4096#64]); adi
    · cases r <;> first | cases hr | skip
      all_goals rw [← hG]; states; cells [Abs.ret, Nat.reduceMul]
      · rw [f2 _ rfl (by decide) (by decide)]; exact s5
      · rw [sv _ rfl]; exact cbp
      · rw [f2 _ rfl (by decide) (by decide)]; exact s4
      · rw [f2 _ rfl (by decide) (by decide)]; exact s3
      · rw [f2 _ rfl (by decide) (by decide)]; exact s2'
      · rw [f2 _ rfl (by decide) (by decide)]; exact s1
  · refine absurd ?_ hc3.2
    exact BitVec.eq_of_toNat_eq (by have := hc3.1; simp only [BitVec.toNat_ofNat] at this ⊢; omega)

end

#guard_axioms main_at

end ProverAsm.Bus.X64.Sort.MainB
