module

public import ProverX64V3Clmul.Whir.SumStrips.Rows

/-!
# The sparse transform's second pass: a whole strip

- `rowTurn`: a row's three copies, up to the next row or the strip's end. `allRows`, `allStrips`: all of them.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult ev_ptr add64 sub64 mul64 and64 or64)
open ProverX64V3Clmul.Whir.RunReplica (tw noOwn at_of sCut)

@[expose] public section

/-- **After a row**: the next row, or the strip's end. -/
def RowEnd [Host] (A : SumAt) (D : SumData) (c : Claim) (m : MachineData) (S k : Nat) (bs : List (BitVec 64 × Nat)) (d : DataMem) (b1 b2 : BitVec 64 × Nat) (s r : Nat)
    (st : MachineState) : Prop :=
  (r + 1 < D.rows ∧ ∃ g, AT A D c m S k bs d cR (Rw A D c b1 b2 s (r + 1)) g st) ∨ (r + 1 = D.rows ∧ StripEnd A D c m S k bs d b1 b2 s st)

end

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d d0 : DataMem} {b1 b2 b : BitVec 64 × Nat} {s r : Nat}

/-- The bytes before the last copy, as the code adds them. -/
theorem or_add {h l : Nat} (hh : h < 64) (hl : l % 64 = 0) : l ||| h = l + h := by
  obtain ⟨q, rfl⟩ : ∃ q, l = 2 ^ 6 * q := ⟨l / 64, by omega⟩
  exact (Nat.two_pow_add_eq_or_of_lt hh q).symm

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k kr : Nat} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem noLim {env : Env} {q : BitVec 64} : ¬ InLim env [] q := by rintro ⟨_, h, _⟩; cases h

section
variable (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (T : Two A D b1 b2 bs) (hS : 368 + rt.budget ≤ S)
include hp hcl hsg T hS

/-- **A row.** -/
theorem rowTurn (hA : AT A D c m S k bs d cR (Rw A D c b1 b2 s r) g st) : Eventually (Tr rt A D c ids tb m S bs) (RowEnd A D c m S k bs d b1 b2 s r) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have hle := hcl.le
  have eE : El D = D.rows * 16 := rfl
  have hl := step_lift (rt := rt) (ids := ids) (tb := tb) (A := A) (D := D) (c := c) (m := m) (S := S) (bs := bs) (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))
  have hP := hA.p.p
  have hr := hP.hr
  have h1 := hP.ge
  have h2 := hP.lt
  have hR := hP.mem
  obtain ⟨d1, d2, hN, hW⟩ := dst_in hcl hr h1 h2
  have hh := hd_lt (dst A r s)
  have hln : ln (hd (dst A r s)) + hd (dst A r s) ≤ 384 := by show (384 - hd (dst A r s)) / 64 * 64 + _ ≤ _; omega
  have hln0 : 64 ≤ ln (hd (dst A r s)) := by show 64 ≤ (384 - hd (dst A r s)) / 64 * 64; omega
  have hln6 : ln (hd (dst A r s)) % 64 = 0 := Nat.mul_mod_left _ _
  have hlt : 384 - hd (dst A r s) - ln (hd (dst A r s)) = (384 - hd (dst A r s)) % 64 := by show _ - (384 - hd (dst A r s)) / 64 * 64 = _; omega
  -- the code's numbers
  obtain ⟨c36, c38, c39⟩ := cons_at hA
  have e1 : dstS.eval (cR.envAt k g st.data) = dst A r s := dstS_eval c36 c38 c39 hP.g53 hP.g62
  have e2 : rowS.eval (cR.envAt k g st.data) = BitVec.ofNat 64 384 := rowS_eval c36
  have e3 : headS.eval (cR.envAt k g st.data) = BitVec.ofNat 64 (hd (dst A r s)) := head_eval e1 e2 (by omega)
  -- to the first copy
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k bs d cC1 (Cp A D c m S b1 b2 s r st.data.dmem 0) g st ∧ Rd A D c b1 s r st.data.dmem) ?_ fun st1 ⟨g1, hA1, hR1⟩ ↦ ?_
  · refine walkAt hl hp hok hC sCut hA (by simp) noOwn wR (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, hk⟩ := hk
    have lo : ∀ i, i < 66 ∨ i = 78 → gOf σR (cR.envAt k g st.data) i = g i := fun i hi ↦
      ChunkWalk.gOf_none (by simp [σR, List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 66 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 67 by omega),
        beq_eq_false_iff_ne.mpr (show i ≠ 68 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 69 by omega)])
    have q66 : gOf σR (cR.envAt k g st.data) 66 = dst A r s := e1
    have q68 : gOf σR (cR.envAt k g st.data) 68 = BitVec.ofNat 64 (384 - hd (dst A r s)) := by
      show BinOp.apply .sub .W64 (rowS.eval _) (headS.eval _) = _
      rw [e2, e3, sub64]
      conv_lhs => rw [show 384 = 384 - hd (dst A r s) + hd (dst A r s) by omega, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have q69 : gOf σR (cR.envAt k g st.data) 69 = BitVec.ofNat 64 (16 * s) := mulS_eval (p := .var 36) (q := .var 53) c36 hP.g53
    have hq : ∀ q, ¬ scratchRet m S q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h ↦
      sameStk hok hA sCut hm (edge_lim hk) fun h' ↦ h (LibcWitness.scratch_scratchRet h')
    refine .done _ ⟨_, step (B := cC1) hok hC hA sCut noOwn sC1 hm hpc hk (by simp) (by simp) (own66 hcl hr h1 h2 q66) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun _ ↦
      ⟨⟨hP.toRowG.of lo, q66, e3, q68, q69⟩, ⟨fun _ _ _ ↦ rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩⟩, ?_⟩
    exact hR.stk hcl hsg T.m1 T.n1 h2 (Nat.le_of_lt hr) h1 hq
  clear hA e1 e2 e3 c36 c38 c39 hP hR
  have hP := hA1.p.p
  -- the first copy
  refine Eventually.bindR (rowCpy (P' := Cp A D c m S b1 b2 s r st1.data.dmem (0 + hd (dst A r s))) (B' := cC2) (e := hd (dst A r s)) hp hcl hsg T hS hr h1 h2 hR1 hA1 sC1 sCut rfl wC1 rfl rfl hP.g66
    (by omega) hP.cop hP.g67 (hP.g66.trans (BitVec.add_zero _).symm) (hP.g63.trans (BitVec.add_zero _).symm) fun d' h ↦ ⟨hP.toCopyG, h⟩) fun st2 hA2 ↦ ?_
  rw [Nat.zero_add] at hA2
  clear hA1
  have hP2 := hA2.p.p
  obtain ⟨c36, c38, c39⟩ := cons_at hA2
  -- to the streamed part
  have hO : OwnOk (CX A D c m S bs d) [(66, 384)] g1 := own66 hcl hr h1 h2 hP.g66
  have a68 : BinOp.apply .and .W64 (g1 68) (BitVec.ofNat 64 (2 ^ 64 - 64)) = BitVec.ofNat 64 (ln (hd (dst A r s))) := by
    rw [and64, hP.g68]
    apply BitVec.eq_of_toNat_eq
    rw [and_m64, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k bs d cN (St A D c m S b1 b2 s r st1.data.dmem 0) g st) ?_ fun st3 ⟨g3, hA3⟩ ↦ ?_
  · refine walkAt hl hp hok hC sCut hA2 (by simp) hO wC2 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with hk | ⟨rfl, hk⟩
    · have h := conds_mem hcs hk
      rw [noLine, ev_eq] at h
      have h : BinOp.apply .and .W64 (g1 68) (BitVec.ofNat 64 (2 ^ 64 - 64)) = BitVec.ofNat 64 0 := of_decide_eq_true h
      rw [a68] at h
      have := ofNat_inj (by omega) (by decide) h; omega
    have lo : ∀ i, i < 70 ∨ i = 78 → gOf σN (cC2.envAt k g1 st2.data) i = g1 i := fun i hi ↦
      ChunkWalk.gOf_none (by simp [σN, List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 70 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 71 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 72 by omega),
        beq_eq_false_iff_ne.mpr (show i ≠ 73 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 74 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 75 by omega)])
    have q70 : gOf σN (cC2.envAt k g1 st2.data) 70 = dst A r s + BitVec.ofNat 64 (hd (dst A r s) + 64 * 0) := by
      show BinOp.apply .add .W64 (g1 66) (g1 67) = _
      rw [add64, hP.g66, hP.g67]; rfl
    have q71 : gOf σN (cC2.envAt k g1 st2.data) 71 = src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 64 * 0) := by
      show BinOp.apply .add .W64 (g1 63) (g1 67) = _
      rw [add64, hP.g63, hP.g67]; rfl
    have f1 := dst2_eval (env := cC2.envAt k g1 st2.data) (A := A) (r := r) (s := s) c38 c39 hP.g65 hP.g69
    have f2 : dst2S.eval (cC2.envAt k g1 st2.data) = dst A r s := by
      show BinOp.apply .add .W64 ((Sym.bin .mul .W64 (.var 39) (.var 65)).eval _) (BinOp.apply .add .W64 (g1 38) ((dstS.tri (.bin .shl .W64 (.var 69) (.lit 3))).eval _)) = _
      rw [add64, add64, BitVec.add_comm]; exact f1
    have f3 : head2S.eval (cC2.envAt k g1 st2.data) = BitVec.ofNat 64 (hd (dst A r s)) := head_eval f2 (rowS_eval c36) (by omega)
    have q74 : gOf σN (cC2.envAt k g1 st2.data) 74 = dst A r s + BitVec.ofNat 64 (hd (dst A r s)) := by
      show BinOp.apply .add .W64 (head2S.eval _) (BinOp.apply .add .W64 (g1 38) (BinOp.apply .add .W64 ((dstS.tri (.bin .shl .W64 (.var 69) (.lit 3))).eval _)
        ((Sym.bin .mul .W64 (.var 39) (.var 65)).eval _))) = _
      rw [add64, add64, add64, f3, ← BitVec.add_assoc (g1 38)]
      refine (congrArg (BitVec.ofNat 64 (hd (dst A r s)) + ·) f1).trans (BitVec.add_comm _ _)
    have q75 : gOf σN (cC2.envAt k g1 st2.data) 75 = src b1 r + BitVec.ofNat 64 (hd (dst A r s) + 32) := by
      show BinOp.apply .add .W64 (head2S.eval _) (g1 78) = _
      rw [add64, f3, hP.g78, BitVec.add_comm, add_ofNat_add, Nat.add_comm 32]
    have hq : ∀ q, ¬ scratchRet m S q → st'.data.dmem.get? q = st2.data.dmem.get? q := fun q h ↦
      hm.sameOutside_within hA2.wf (edge_lim hk) q fun hl ↦ h (LibcWitness.scratch_scratchRet (hok.limF sCut hA2.fixed hl))
    have hOn : OwnOk (CX A D c m S bs d) [(70, 64), (71, 64)] (gOf σN (cC2.envAt k g1 st2.data)) := lineOwn hcl hsg T hr h1 h2 q70 q71 (by omega)
    exact .done _ ⟨_, step (B := cN) hok hC hA2 sCut hO sCut hm hpc hk (by simp) (by simp) hOn (cN_al _ _ q70 q71 rfl q74 q75)
      (cN_bd _ _ q70 (by rw [toNat_off hN (by omega)]; unfold hd; omega)) fun _ ↦
        ⟨⟨hP.toCopyG.of lo, hP2.cop.stk hcl hr h1 h2 (by omega) hq⟩, q70, q71, rfl, a68, q74, q75, by omega⟩⟩
  refine Eventually.bindR (stream hp hcl hsg T hR1 (ln (hd (dst A r s)) / 64 - 1) 0 g3 st3 (by omega) hA3) fun st4 ⟨g4, hA4⟩ ↦ ?_
  clear hA2 hA3 hP2 hP
  have hP := hA4.p.p
  -- to the last copy
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k bs d cC3 (La A D c m S b1 b2 s r st1.data.dmem (hd (dst A r s) + ln (hd (dst A r s)))) g st) ?_ fun st5 ⟨g5, hA5⟩ ↦ ?_
  · refine walkAt hl hp hok hC sCut hA4 (by simp) noOwn wM (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, hk⟩ := hk
    have lo : ∀ i, i ≠ 76 → i ≠ 77 → gOf σM (cM.envAt k g4 st4.data) i = g4 i := fun i h1 h2 ↦
      ChunkWalk.gOf_none (by simp [σM, List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2])
    have q76 : gOf σM (cM.envAt k g4 st4.data) 76 = BitVec.ofNat 64 (hd (dst A r s) + ln (hd (dst A r s))) := by
      show BinOp.apply .or .W64 (g4 73) (g4 67) = _
      rw [or64, hP.g73, hP.g67]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), or_add hh hln6, Nat.add_comm]
    have q77 : gOf σM (cM.envAt k g4 st4.data) 77 = BitVec.ofNat 64 (384 - hd (dst A r s) - ln (hd (dst A r s))) := by
      show BinOp.apply .and .W32 (g4 68) (BitVec.ofNat 64 63) = _
      rw [hP.g68, hlt]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
      rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hq : ∀ q, ¬ scratchRet m S q → st'.data.dmem.get? q = st4.data.dmem.get? q := fun q h ↦
      sameStk hok hA4 sCut hm (edge_lim hk) fun h' ↦ h (LibcWitness.scratch_scratchRet h')
    exact .done _ ⟨_, step (B := cC3) hok hC hA4 sCut noOwn sC3 hm hpc hk (by simp) (by simp) (own66 hcl hr h1 h2 ((lo 66 (by decide) (by decide)).trans hP.g66)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) fun _ ↦ ⟨⟨hP.toCopyG.of fun i hi ↦ lo i (by omega) (by omega), hP.cop.stk hcl hr h1 h2 (by omega) hq⟩, q76, q77⟩⟩
  clear hA4 hP
  have hP := hA5.p.p
  -- the last copy
  refine Eventually.bindR (rowCpy (P' := La A D c m S b1 b2 s r st1.data.dmem 384) (B' := cC4) (n := hd (dst A r s) + ln (hd (dst A r s))) (e := 384 - hd (dst A r s) - ln (hd (dst A r s))) hp hcl hsg T hS hr h1 h2 hR1 hA5
    sC3 sCut rfl wC3 rfl rfl hP.g66 (by omega) hP.cop hP.g77 ?_ ?_ fun d' h ↦ ?_) fun st6 hA6 ↦ ?_
  · show BinOp.apply .add .W64 (g5 76) (g5 66) = _
    rw [add64, hP.g76, hP.g66, BitVec.add_comm]
  · show BinOp.apply .add .W64 (g5 76) (g5 63) = _
    rw [add64, hP.g76, hP.g63, BitVec.add_comm]
  · rw [show hd (dst A r s) + ln (hd (dst A r s)) + (384 - hd (dst A r s) - ln (hd (dst A r s))) = 384 by omega] at h
    exact ⟨⟨hP.toCopyG, h⟩, hP.g76, hP.g77⟩
  -- after the row
  have hP6 := hA6.p.p
  obtain ⟨c36, c38, c39⟩ := cons_at hA6
  have hO6 : OwnOk (CX A D c m S bs d) [(66, 384)] g5 := own66 hcl hr h1 h2 hP.g66
  have left : (Sym.bin .sub .W64 (.var 64) (.var 36)).eval (cC4.envAt k g5 st6.data) = BitVec.ofNat 64 ((D.rows - (r + 1)) * 16) := by
    show BinOp.apply .sub .W64 (g5 64) (g5 36) = _
    rw [sub64, hP6.g64, show g5 36 = _ from c36, show (D.rows - r) * 16 = (D.rows - (r + 1)) * 16 + 16 by omega, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  refine walkAt hl hp hok hC sCut hA6 (by simp) hO6 wC4 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i, hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
  have hno := noRow_eval (env := cC4.envAt k g5 st6.data) c36 left (by omega)
  have rd : (∀ q, ¬ scratch m S q → ¬ InLim (cC4.envAt k g5 st6.data) [] q → st'.data.dmem.get? q = st6.data.dmem.get? q) → Rd A D c b1 s (r + 1) st'.data.dmem := fun hsm ↦
    (hR1.next hcl hsg T.m1 T.n1 hr h1 h2 hP6.cop).stk hcl hsg T.m1 T.n1 h2 (by omega) h1 fun q h ↦ hsm q (fun h' ↦ h (LibcWitness.scratch_scratchRet h')) noLim
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with ⟨hr', hk⟩ | ⟨⟨hr', rfl⟩, hk⟩
  · have hr' := of_decide_eq_true (hno.symm.trans (conds_mem hcs hr'))
    have er : r + 1 = D.rows := by omega
    have hcc : lastC.eval (cC4.envAt k g5 st6.data) = decide (s + 1 = c.stop) := by
      rw [lastC, ev_eq]
      show decide (BinOp.apply .add .W64 (g5 53) (BitVec.ofNat 64 1) = g5 3) = _
      rw [add64, hP6.g53, hP6.g3, ← BitVec.ofNat_add]
      exact decide_eq_decide.mpr ⟨fun q ↦ ofNat_inj (by omega) (by omega) q, fun q ↦ by rw [q]⟩
    have kd := fun hsm ↦ Rd.last hcl h2 (er ▸ rd hsm)
    refine .done _ (.inr ⟨er, ?_⟩)
    rcases hk with ⟨⟨hc, rfl⟩, hk⟩ | ⟨⟨hc, rfl⟩, hk⟩
    · have hc := of_decide_eq_true (hcc.symm.trans (conds_mem hcs hc))
      exact .inr ⟨hc, _, step (B := cX) hok hC hA6 sCut hO6 sX hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hsm ↦ ⟨hP6.toBuf, hc ▸ kd hsm⟩⟩
    · have hc := of_decide_eq_false (hcc.symm.trans (conds_mem hcs hc))
      obtain ⟨f1, f2⟩ := frameAt hcl hsg hA6
      refine .inl ⟨by omega, _, step (B := cD) hok hC hA6 sCut hO6 sD hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (al16_ok (f := g5 17) (base0 sD) f1 f2) fun hsm ↦
        ⟨hP6.toBuf.of fun i hi ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 53 by omega)]), ?_, by omega, by omega, kd hsm⟩⟩
      show BinOp.apply .add .W64 (g5 53) (BitVec.ofNat 64 1) = _
      rw [add64, hP6.g53, ← BitVec.ofNat_add]
  · have hr' := of_decide_eq_false (hno.symm.trans (conds_mem hcs hr'))
    have lo : ∀ i < 62, gOf σR' (cC4.envAt k g5 st6.data) i = g5 i := fun i hi ↦
      ChunkWalk.gOf_none (by simp [σR', List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 62 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 63 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 64 by omega),
        beq_eq_false_iff_ne.mpr (show i ≠ 65 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 78 by omega)])
    have f1 := mulS_eval (env := cC4.envAt k g5 st6.data) (tri_eval (q := .var 36) c36) (q := .lit 8) rfl
    have f2 := rowS_eval (env := cC4.envAt k g5 st6.data) c36
    refine .done _ (.inl ⟨by omega, _, step (B := cR) hok hC hA6 sCut hO6 sCut hm hpc hk (by simp) (by simp) noOwn (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun hsm ↦
      ⟨⟨hP6.toBuf.of fun i hi ↦ lo i (by omega), (lo 53 (by decide)).trans hP6.g53, h1, h2, by omega, ?_, ?_, left, ?_, ?_⟩, rd hsm⟩⟩)
    · show BinOp.apply .add .W64 (g5 62) (BitVec.ofNat 64 1) = _
      rw [add64, hP6.g62, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (g5 63) ((Sym.bin .mul .W64 (dstS.tri (.var 36)) (.lit 8)).eval _) = _
      rw [f1, add64, hP6.g63]; unfold src; rw [add_ofNat_add]; congr 2
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g5 65) = _
      rw [add64, hP6.g65, ← BitVec.ofNat_add]; congr 1; omega
    · show BinOp.apply .add .W64 (rowS.eval _) (g5 78) = _
      rw [f2, add64, hP6.g78]; unfold src; rw [add_ofNat_add, add_ofNat_add, BitVec.add_comm, add_ofNat_add]; congr 2

/-- **All rows of a strip.** -/
theorem allRows : ∀ n r g st, r + n + 1 = D.rows → AT A D c m S k bs d cR (Rw A D c b1 b2 s r) g st → Eventually (Tr rt A D c ids tb m S bs) (StripEnd A D c m S k bs d b1 b2 s) st := by
  intro n
  induction n with
  | zero =>
    intro r g st hr hA
    refine Eventually.monoR (rowTurn hp hcl hsg T hS hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  | succ n ih =>
    intro r g st hr hA
    refine Eventually.bindR (rowTurn hp hcl hsg T hS hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, g1, h⟩ | ⟨h, -⟩
    · exact ih (r + 1) g1 st1 (by omega) h
    · omega

end

/-- **All strips.** -/
theorem allStrips (hp : Placed code k) (hpr : Placed RunReplica.code kr) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d) (hS : 992 + rt.budget ≤ S) (T : Two A D b1 b2 bs) :
    ∀ n s g st, s + n + 1 = c.stop → AT A D c m S k bs d cD (Hd A D c b1 b2 s) g st →
      Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d cX (fun g d ↦ Buf c b1 b2 g ∧ Kd A D c c.stop d) g st) st := by
  have one : ∀ s g st, AT A D c m S k bs d cD (Hd A D c b1 b2 s) g st → Eventually (Tr rt A D c ids tb m S bs) (StripEnd A D c m S k bs d b1 b2 s) st := fun s g st hA ↦ by
    refine Eventually.bindR (toSum hp hpr hcl hsg hS T hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine Eventually.bindR (toRows hp hcl hsg T h1) fun st2 ⟨g2, h2⟩ ↦ ?_
    have := hcl.rows.1
    exact allRows hp hcl hsg T (by omega) (D.rows - 1) 0 g2 st2 (by omega) h2
  intro n
  induction n with
  | zero =>
    intro s g st hs hA
    refine Eventually.monoR (one s g st hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h, -⟩ | ⟨-, h⟩
    · omega
    · exact h
  | succ n ih =>
    intro s g st hs hA
    refine Eventually.bindR (one s g st hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, g1, h⟩ | ⟨h, -⟩
    · exact ih (s + 1) g1 st1 (by omega) h
    · omega

end

end

end ProverX64V3Clmul.Whir.SumStrips
