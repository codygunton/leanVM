module

public import ProverAsm.Whir.Rec.Weights.DenseInv
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The dense expansion of the queries: the arithmetic and `memset` of its buffers' room (x86-64)

- `padOf`, `pad_word`, `half_word`, `high_word`, `tens_word`: the sizes as the code computes them.
- `no_over`, `no_above`: the overflow tests before an allocation fail.
- `memset_mid`: `memset` over the start of a held block.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverX64V3Clmul.Whir.Open
open LeanVM.Parameters

set_option linter.unusedSectionVars false

/-- The number of the queries' places: the queries filled up to groups of eight. -/
@[expose] public def padOf (q : Nat) : Nat := (q + 7) / 8 * 8

public section

theorem pad_word : ∀ q < 1001, (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 q) 7#64) 0#64 then BitVec.ofNat 64 q
    else BinOp.apply .add .W64 8#64 (BinOp.apply .and .W64 576460752303423480#64 (BitVec.ofNat 64 q))) = BitVec.ofNat 64 (padOf q) := by decide +kernel

theorem half_word : ∀ mu < 31, BinOp.apply .shr .W64 (BitVec.ofNat 64 mu) 1#64 = BitVec.ofNat 64 (mu / 2) := by decide +kernel

theorem high_word : ∀ mu < 31, BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 mu)) (BitVec.ofNat 64 (mu / 2))) 63#64 = BitVec.ofNat 64 (mu - mu / 2) := by decide +kernel

theorem tens_word : ∀ lo < 16, BinOp.apply .and .W32 (BitVec.ofNat 64 lo) 63#64 = BitVec.ofNat 64 lo := by decide +kernel

theorem pad_le {q : Nat} (h0 : 0 < q) (h : q ≤ 1000) : q ≤ padOf q ∧ padOf q ≤ 1000 := by unfold padOf; omega

theorem or_flags (x y : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x 0#64) (BinOp.apply .merge .W8 y 0#64)) 0#64 = true := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, BitVec.replaceLow, Width.bits]
  bv_decide

/-- The overflow tests before an allocation do not both pass the panic's way. -/
theorem no_over [Kraken.Labels] {env : Env} {x y : NativeRustcX64.Sym} {c c' : SBool}
    (hl : (SBool.not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0))) (.bin .merge .W8 y (.ite c' (.lit 1) (.lit 0)))) (.lit 0))).eval env = true) (h : c.eval env = false) (h' : c'.eval env = false) : False := by
  have hl : (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (x.eval env) (if c.eval env then 1#64 else 0#64)) (BinOp.apply .merge .W8 (y.eval env) (if c'.eval env then 1#64 else 0#64))) 0#64) = true := hl
  simp only [h, h', Bool.false_eq_true, ite_false, or_flags, Bool.not_true] at hl

/-- A pointer that a walk found to be none, or some. -/
theorem rax_not [Kraken.Labels] {env : Env} {v : NativeRustcX64.Sym} (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 v v) (.lit 0))).eval env = true) (h0 : v.eval env = 0) : False := by
  have h : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (v.eval env) (v.eval env)) 0#64) = true := h
  rw [h0] at h
  revert h
  decide

theorem rax_is [Kraken.Labels] {env : Env} {v : NativeRustcX64.Sym} (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 v v) (.lit 0))).eval env = false) : v.eval env = 0 := by
  have h : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (v.eval env) (v.eval env)) (BitVec.ofNat 64 0)) = false := h
  have h := (is_eq (by simpa using h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (v.eval env) (v.eval env)) (BitVec.ofNat 64 0) = true)).mpr rfl
  rwa [show ∀ x : BitVec 64, BinOp.apply .and .W64 x x = x from fun x ↦ by simp [BinOp.apply, ext_W64, low_W64]] at h

theorem no_above [Kraken.Labels] {env : Env} {a b : NativeRustcX64.Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) (h : x ≤ y) (hy : y < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = false := by
  show (!CmpOp.apply .ult .W64 (a.eval env) (b.eval env) && !CmpOp.apply .eq .W64 (a.eval env) (b.eval env)) = false
  rw [ha, hb, ProverAsm.Commit.X64.Keep.ult_nat (by omega) hy, ProverAsm.Commit.X64.Keep.eq_nat (by omega) hy]
  rcases Nat.lt_or_eq_of_le h with h | h <;> simp [h]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {st s0 : MachineState} {L : List (Nat × Nat)} {R : MachineState → Prop}

/-- **`memset` with zero over the first `n` bytes of the held block `c`.** -/
theorem memset_mid (hms : MemsetSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S) {c : BitVec 64 × Nat} {n : Nat}
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines own L st.data) (hc : c ∈ own) (hnc : c ∉ own1) (hn : n ≤ c.2)
    (hpc : st.pc = Kraken.label! "memset") (hr : Reaches s0 st) (hdi : reg st.data .rdi = c.1) (hsi : reg st.data .rsi = BitVec.ofNat 64 0) (hdx : (reg st.data .rdx).toNat = n)
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines own L st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      BytesAt st'.data.dmem c.1 (List.replicate n 0) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have h1 := H.rsp
  have l1 := hk.la.2.2 _ (hk.own.live _ hc)
  have hoff : ∀ x ∈ own, x ≠ c → ∀ q, InRange x.1 x.2 q → ¬ InRange c.1 c.2 q := fun x hx hxc q h3 h4 ↦ hxc (live_eq hk.la (hk.own.live _ hx) (hk.own.live _ hc) h3 h4)
  obtain ⟨-, q2, q3, -⟩ := part H hk hc (o := 0) (n := n) (by omega)
  have q0 : off c.1 0 = c.1 := BitVec.add_zero _
  rw [q0] at q2 q3
  have hW : ∀ x, InRange c.1 n x → Mine S ps own m0 x := fun x hx ↦ .inr (.inr ⟨_, hc, q3 x hx⟩)
  obtain ⟨p1, p2, p3, -⟩ := plain_pre H hk (by decide) (by decide) hSr (W := InRange c.1 n) hW
  have hrs : (rspOf st.data).toNat = (rspOf m0).toNat - (recFrame + 8) := by rw [hk.rsp, H.sub (by omega)]
  refine lib_step hms hpc ⟨⟨ProverAsm.Runtime.StackOk.down p1 (Nat.zero_le _), ?_, ?_, ?_⟩, p1, ?_⟩ hr fun st' hpc' hsp hq _ hr' ↦ ?_
  · rw [hdi, hdx]; exact fun i hi ↦ l1.1 i (Nat.lt_of_lt_of_le hi hn)
  · rw [hdi, hdx]; exact q2
  · rw [hdi, hdx]
    have hw8 : NoWrap (rspOf st.data) 8 := by unfold NoWrap; omega
    have ha : Apart c.1 c.2 (rspOf st.data) 8 := Fragment.apart_of_disjoint l1.2.2.2.2.1 (by decide) l1.2.1 hw8 fun x hx hx' ↦ hk.own_stk H hc hx (H.stkR.mpr (by
      have := (inRange_iff hw8).mp hx'
      omega))
    unfold Apart at ha ⊢
    omega
  · have e : CopyMem Sr st.data = fun x ↦ scratchRet st.data Sr x ∨ InRange c.1 n x := by
      funext x
      unfold CopyMem
      rw [hdi, hdx, or_comm]
    rw [e]
    exact p3
  obtain ⟨⟨⟨d, hq, hds⟩, hkept⟩, hdf⟩ := hq
  obtain ⟨-, hz, hso, hsv⟩ := hq
  rw [hdi, hdx] at hso hz
  rw [hsi] at hz
  have hoffs : ∀ q, InRange c.1 n q → ¬ scratchRet st.data Sr q := fun q hq hs ↦ hk.own_stk H hc (q3 q hq) (stk_ret H (hk.callee_ret H (by decide) hSr hs))
  have hx := hM.wrote H hAr hSr hsp hdf hkept (W := InRange c.1 n) (L' := []) (fun q hq ↦ ?_) hW (fun o' ho' hw ↦ ?_) (fun x hx q hq hw ↦ hoff x (hM.sub x hx) (fun he ↦ hnc (he ▸ hx)) q hq (q3 q hw)) fun q hq hw ↦ hk.own_ps H hc (q3 q hw) hq
  · rw [List.append_nil] at hx
    exact cont st' hx hpc' hsv.1 (fun i hi ↦ (hds _ fun hx ↦ hoffs _ (inRange_lt' (by rw [List.length_replicate] at hi; exact hi)) (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))).trans (hz i hi)) hr'
  · exact (hds q fun h ↦ hq (.inr h)).trans (hso q fun h ↦ hq (.inl h))
  · have hs := slot_cases H hAr (F := recFrame) (by omega) ho'
    exact ((hk.own_src hc (q3 _ hw)).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩).elim

/-- Zeros as a list of words. -/
theorem has_zero {m : MachineData} {p : BitVec 64} {n : Nat} (h : BytesAt m.dmem p (List.replicate (8 * n) 0)) : Has n (fun _ ↦ 0) p m := fun i hi ↦ by
  have hb : ∀ j < 8, m.dmem.get? (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = some 0 := fun j hj ↦ by
    have := h (8 * i + j) (by rw [List.length_replicate]; omega)
    rw [List.getElem_replicate] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact this
  show wordOf m.dmem (p + BitVec.ofNat 64 (8 * i)) 8 = 0
  unfold wordOf
  rw [List.map_congr_left (g := fun _ ↦ 0) fun j hj ↦ by rw [hb j (List.mem_range.mp hj)]; exact Nat.zero_mul _]
  rfl

end

#guard_axioms memset_mid

end

end ProverAsm.Whir.Rec.Weights
