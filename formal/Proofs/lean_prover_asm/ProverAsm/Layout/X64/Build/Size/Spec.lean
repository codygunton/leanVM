module

public import ProverAsm.Layout.X64.Build.Size.State
public import ProverAsm.Heavy

/-!
# `Witness::committed_size` inlined into `cpu::prove_execution` meets its contract

**`size_spec`**: with `prove_execution`'s code placed at `k`, from `SizePre` at 2658 the run reaches 2950. RSP, the
callee-saved registers, the direction flag and all memory but 32 bytes of the frame are as at the start (`Keep`), and
R9 is the public input's address. R8 has the sum that the code computes. The contract does not say its value: the
prover's statement does not have it. The code calls nothing, so there is no premise on a callee and no stop.

`n` is the count of entries that are done. `D` is the count that the vector loops do: all but the last one to sixteen,
or one to four.
-/

namespace ProverAsm.Layout.X64.Committed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open NativeRustcX64.Sym.Lin (add_apply mul_apply)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

public section

/-! ## The values -/

theorem sub_apply (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply]

theorem eq_apply (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by simp [CmpOp.apply]

theorem ult_apply (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = x.ult y := by simp [CmpOp.apply]

theorem ult32_apply (x y : BitVec 64) :
    CmpOp.apply .ult .W32 x y = decide (x.toNat % 2 ^ 32 < y.toNat % 2 ^ 32) := by
  show BitVec.ult (x.setWidth 32) (y.setWidth 32) = _
  rw [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_setWidth]

/-- The low bits of a word, as the code masks them. -/
theorem mask_apply (x : BitVec 64) {j : Nat} (hj : j ≤ 4) :
    (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 (2 ^ j - 1))).toNat = x.toNat % 2 ^ j := by
  have h1 : 2 ^ j ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hj
  have h2 : 2 ^ j ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by omega)
  show ((((x.setWidth 32).setWidth 64).setWidth 32 &&&
    (BitVec.ofNat 64 (2 ^ j - 1)).setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have e1 : (2 ^ j - 1) % 2 ^ 64 % 2 ^ 32 = 2 ^ j - 1 := by omega
  have e2 : x.toNat % 2 ^ 32 % 2 ^ 64 % 2 ^ 32 = x.toNat % 2 ^ 32 := by omega
  rw [e1, e2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ h2]
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos j)
  omega

/-- **The entries that a vector loop leaves**: one to `2 ^ j`, up to a multiple of `2 ^ j`. -/
theorem rest_eval [Kraken.Labels] {env : Env} {x : Sym} {j : Nat} (hj : j ≤ 4) :
    ((restS x (2 ^ j - 1)).eval env).toNat =
      if (x.eval env).toNat % 2 ^ j = 0 then 2 ^ j else (x.eval env).toNat % 2 ^ j := by
  have hm := mask_apply (x.eval env) hj
  have h1 : 2 ^ j ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hj
  have h0 := Nat.two_pow_pos j
  have hlt := Nat.mod_lt (x.eval env).toNat h0
  show (if (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (x.eval env))
      (BitVec.ofNat 64 (2 ^ j - 1))) (BitVec.ofNat 64 0))) then
      BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (x.eval env)) (BitVec.ofNat 64 (2 ^ j - 1))
      else BitVec.ofNat 64 (2 ^ j - 1 + 1)).toNat = _
  generalize BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (x.eval env)) (BitVec.ofNat 64 (2 ^ j - 1)) = y at hm ⊢
  have hc : CmpOp.apply .eq .W32 y (BitVec.ofNat 64 0) = decide (y.toNat = 0) := by
    show (y.setWidth 32 == (BitVec.ofNat 64 0).setWidth 32) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hc, ← hm]
  by_cases h : y.toNat = 0
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]

/-- An entry's address, as the code computes it. -/
theorem entry_eval [Kraken.Labels] {env : Env} {x y : Sym} {D : Nat} (h : y.eval env = BitVec.ofNat 64 D) :
    (entryS x y).eval env = x.eval env + BitVec.ofNat 64 (24 * D) := by
  show BinOp.apply .add .W64 (x.eval env) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (y.eval env)
    (BinOp.apply .mul .W64 (y.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [add_apply, mul_apply, add_apply, mul_apply, h, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul,
    show (D + D * 2) * 8 = 24 * D by omega]

theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem ofNat_sub {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

section
variable [Host] {k : Nat} {p w : BitVec 64} {len : Nat} {m : MachineData}

/-- The registers that hold at every cut but the last loop's. -/
structure Com (p : BitVec 64) (len : Nat) (w : BitVec 64) (m d : MachineData) : Prop where
  keep : Keep m d
  rax : reg d .rax = BitVec.ofNat 64 len
  rcx : reg d .rcx = p
  r9 : reg d .r9 = w

/-- The result: what the fragment keeps, and the public input's address in R9. -/
@[expose] def Post (w : BitVec 64) (m d : MachineData) : Prop := Keep m d ∧ reg d .r9 = w

theorem SizePre.small (h : SizePre p len w m) : 24 * len ≤ 2 ^ 64 := by
  have := h.itemsNoWrap
  unfold NoWrap at this
  omega

/-! ## One entry at a time -/

/-- **The last loop**, from entry `len - n`. -/
theorem run1 (hp : Placed code k) (h : SizePre p len w m) : ∀ (n : Nat) (d : MachineData), Keep m d → reg d .r9 = w →
    0 < n → n ≤ len → reg d .rax = BitVec.ofNat 64 n →
    reg d .rcx = p + BitVec.ofNat 64 (24 * (len - n)) + BitVec.ofNat 64 8 →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 2950) ∧ Post w m st.data)
      ⟨d, Host.addrOf (k + 2941)⟩ := by
  have hs := h.small
  intro n
  induction n with
  | zero => intro _ _ _ h0; omega
  | succ n ih =>
    intro d hK h9 _ hle hax hcx
    have hwf : (c1.envAt k (gD d (p + BitVec.ofNat 64 (24 * (len - (n + 1)))) p len w) d).WFRo :=
      cut_wf h hK (by omega)
    have hM : Match (c1.envAt k (gD d (p + BitVec.ofNat 64 (24 * (len - (n + 1)))) p len w) d) c1.S d :=
      cut_match h hK (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact hcx) (fun _ hq => by cases hq)
        fun _ hq => by cases hq
    have hkp := w1_keep
    simp only [Bool.and_eq_true] at hkp
    have hax' : ∀ st : MachineState, Match (c1.envAt k (gD d (p + BitVec.ofNat 64 (24 * (len - (n + 1)))) p len w) d)
        w1.S0 st.data → Keep m st.data ∧ reg st.data .r9 = w ∧ reg st.data .rax = BitVec.ofNat 64 n := fun st hm => by
      refine ⟨keep_leaf h hK hwf hm hkp.1 hkp.2, (hm.regs _ _ w1_regs.1).trans ((cut_reg .r9).trans h9),
        (hm.regs _ _ w1_regs.2.1).trans ?_⟩
      show BinOp.apply .sub .W64 (gD d (p + BitVec.ofNat 64 (24 * (len - (n + 1)))) p len w Reg64.rax.idx)
        (BitVec.ofNat 64 1) = _
      rw [sub_apply, gD_reg, hax, ofNat_sub (by omega), Nat.add_sub_cancel]
    refine walk_then hp w1 hwf ⟨trivial, trivial, trivial⟩ rfl hM
      ⟨fun st ⟨hm, hc, hpc⟩ => ?_, fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · obtain ⟨hK1, h91, hax1⟩ := hax' st hm
      have hc1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64
        (gD d (p + BitVec.ofNat 64 (24 * (len - (n + 1)))) p len w Reg64.rax.idx) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = true := hc.1
      rw [sub_apply, gD_reg, hax, ofNat_sub (by omega), Nat.add_sub_cancel, eq_apply] at hc1
      have hn : n ≠ 0 := fun h0 => by subst h0; simp at hc1
      have hst : st = ⟨st.data, Host.addrOf (k + 2941)⟩ := by rw [← hpc]
      rw [hst]
      refine ih st.data hK1 h91 (by omega) (by omega) hax1 ((hm.regs _ _ w1_regs.2.2).trans ?_)
      show p + BitVec.ofNat 64 (24 * (len - (n + 1))) + BitVec.ofInt 64 32 = _
      rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 24 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
        BitVec.add_assoc p, ← BitVec.ofNat_add, show 24 * (len - (n + 1)) + 24 = 24 * (len - n) by omega]
    · obtain ⟨hK1, h91, -⟩ := hax' st hm
      exact .done _ ⟨hpc, hK1, h91⟩

/-- **From 2933**, `D` entries done. -/
theorem run464 (hp : Placed code k) (h : SizePre p len w m) {d : MachineData} (hd : Com p len w m d) {D : Nat}
    (hdx : reg d .rdx = BitVec.ofNat 64 D) (hD : D < len) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 2950) ∧ Post w m st.data)
      ⟨d, Host.addrOf (k + 2933)⟩ := by
  have hwf : (c464.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d).WFRo := cut_wf h hd.keep (by omega)
  have hM : Match (c464.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) c464.S d :=
    cut_match h hd.keep (fun _ hq => by cases hq) (fun _ hq => by cases hq) fun _ hq => by cases hq
  have hkp := w464_keep
  simp only [Bool.and_eq_true] at hkp
  refine walk_then hp w464 hwf ⟨trivial, trivial⟩ rfl hM ⟨fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hst : st = ⟨st.data, Host.addrOf (k + 2941)⟩ := by rw [← hpc]
  have h3 : (Sym.var 3).eval (c464.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) = BitVec.ofNat 64 D :=
    (cut_reg .rdx).trans hdx
  rw [hst]
  refine run1 hp h (len - D) st.data (keep_leaf h hd.keep hwf hm hkp.1 hkp.2)
    ((hm.regs _ _ w464_regs.1).trans ((cut_reg .r9).trans hd.r9)) (by omega) (by omega)
    ((hm.regs _ _ w464_regs.2.1).trans ?_) ((hm.regs _ _ w464_regs.2.2).trans ?_)
  · show BinOp.apply .sub .W64 (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w Reg64.rax.idx)
      (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w Reg64.rdx.idx) = _
    rw [sub_apply, gD_reg, gD_reg, hd.rax, hdx, ofNat_sub (by omega)]
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) ((entryS (.var 2) (.var 3)).eval _) = _
    rw [add_apply, entry_eval h3, BitVec.add_comm, show len - (len - D) = D by omega]
    show gD d (p + BitVec.ofNat 64 (24 * 0)) p len w Reg64.rcx.idx + _ + _ = _
    rw [gD_reg, hd.rcx]

/-! ## Four entries at a time -/

/-- **The loop on four**, with `t` turns left. -/
theorem run4 (hp : Placed code k) (h : SizePre p len w m) {D : Nat} (hD : D < len) : ∀ (t : Nat) (d : MachineData),
    Com p len w m d → reg d .rdx = BitVec.ofNat 64 D → 0 < t → 4 * t ≤ D →
    reg d .rsi + BitVec.ofNat 64 (4 * t) = BitVec.ofNat 64 0 → reg d .rdi = p + BitVec.ofNat 64 (24 * (D - 4 * t)) →
    (∀ env : Env, VecOk env permS (d.zmms.get512 .mm1)) →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 2950) ∧ Post w m st.data)
      ⟨d, Host.addrOf (k + 2907)⟩ := by
  have hs := h.small
  intro t
  induction t with
  | zero => intro _ _ _ h0; omega
  | succ t ih =>
    intro d hd hdx _ hle hsi hdi hv
    have hwf : (c4.envAt k (gD d (p + BitVec.ofNat 64 (24 * (D - 4 * (t + 1)))) p len w) d).WFRo :=
      cut_wf h hd.keep (by omega)
    have hM : Match (c4.envAt k (gD d (p + BitVec.ofNat 64 (24 * (D - 4 * (t + 1)))) p len w) d) c4.S d := by
      refine cut_match h hd.keep (fun q hq => ?_) (fun q hq => ?_) fun _ hq => by cases hq
      · obtain rfl := List.mem_singleton.mp hq
        exact hdi.trans (BitVec.add_zero _).symm
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact hv _
        · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
          exact own_vec r
    have hkp := w4_keep
    simp only [Bool.and_eq_true] at hkp
    obtain ⟨hr, hrdi, hrsi, hrv⟩ := w4_regs
    have hsi' : BitVec.ofNat 64 4 + reg d .rsi + BitVec.ofNat 64 (4 * t) = BitVec.ofNat 64 0 := by
      rw [← hsi, BitVec.add_comm (BitVec.ofNat 64 4), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 4 + 4 * t = 4 * (t + 1) by omega]
    refine walk_then hp w4 hwf ⟨trivial, trivial, trivial⟩ rfl hM
      ⟨fun st ⟨hm, hc, hpc⟩ => ?_, fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
    · have hg : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .r9], reg st.data r = reg d r := fun r hx =>
        (hm.regs _ _ (hr r hx).1).trans (cut_reg r)
      have hc1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
        (gD d (p + BitVec.ofNat 64 (24 * (D - 4 * (t + 1)))) p len w Reg64.rsi.idx))
        (BitVec.ofNat 64 0))) = true := hc.1
      rw [add_apply, gD_reg, eq_apply] at hc1
      have ht : t ≠ 0 := fun h0 => by
        subst h0
        rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsi'
        rw [hsi'] at hc1
        simp at hc1
      have hst : st = ⟨st.data, Host.addrOf (k + 2907)⟩ := by rw [← hpc]
      rw [hst]
      refine ih st.data ⟨keep_leaf h hd.keep hwf hm hkp.1.1.1 hkp.1.2, (hg _ (by simp)).trans hd.rax,
        (hg _ (by simp)).trans hd.rcx, (hg _ (by simp)).trans hd.r9⟩ ((hg _ (by simp)).trans hdx) (by omega) (by omega)
        ?_ ((hm.regs _ _ hrdi).trans ?_) fun _ => perm_vec (hm.vregs _ _ hrv)
      · rw [show reg st.data .rsi = BitVec.ofNat 64 4 + reg d .rsi from (hm.regs _ _ hrsi).trans (by
          show BinOp.apply .add .W64 (BitVec.ofNat 64 4)
            (gD d (p + BitVec.ofNat 64 (24 * (D - 4 * (t + 1)))) p len w Reg64.rsi.idx) = _
          rw [add_apply, gD_reg])]
        exact hsi'
      · show p + BitVec.ofNat 64 (24 * (D - 4 * (t + 1))) + BitVec.ofInt 64 96 = _
        rw [show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 24 * (D - 4 * (t + 1)) + 96 = 24 * (D - 4 * t) by omega]
    · have hg : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .r9], reg st.data r = reg d r := fun r hx =>
        (hm.regs _ _ (hr r hx).2).trans (cut_reg r)
      have hst : st = ⟨st.data, Host.addrOf (k + 2933)⟩ := by rw [← hpc]
      rw [hst]
      exact run464 hp h ⟨keep_leaf h hd.keep hwf hm hkp.1.1.2 hkp.2, (hg _ (by simp)).trans hd.rax,
        (hg _ (by simp)).trans hd.rcx, (hg _ (by simp)).trans hd.r9⟩ ((hg _ (by simp)).trans hdx) hD

/-- **From 2891**, `D0` entries done, a multiple of four, with five or more left. -/
theorem run461 (hp : Placed code k) (h : SizePre p len w m) {d : MachineData} (hd : Com p len w m d) {D0 : Nat}
    (hdx : reg d .rdx = BitVec.ofNat 64 D0) (hD : D0 + 5 ≤ len) (h4 : D0 % 4 = 0) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 2950) ∧ Post w m st.data)
      ⟨d, Host.addrOf (k + 2891)⟩ := by
  have hs := h.small
  have hwf : (c461.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d).WFRo := cut_wf h hd.keep (by omega)
  have hM : Match (c461.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) c461.S d :=
    cut_match h hd.keep (fun _ hq => by cases hq) (fun _ hq => by cases hq) fun _ hq => by cases hq
  have hkp := w461_keep
  simp only [Bool.and_eq_true] at hkp
  obtain ⟨rax, rcx, r9, rdx, rsi, rdi, hv⟩ := w461_regs
  refine walk_then hp w461 hwf ⟨trivial, trivial⟩ rfl hM ⟨fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hst : st = ⟨st.data, Host.addrOf (k + 2907)⟩ := by rw [← hpc]
  have h0 : (Sym.var 0).eval (c461.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) = BitVec.ofNat 64 len :=
    (cut_reg .rax).trans hd.rax
  have h3 : (Sym.var 3).eval (c461.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) = BitVec.ofNat 64 D0 :=
    (cut_reg .rdx).trans hdx
  obtain ⟨R, hR, h1, hR4, hm4⟩ : ∃ R,
      (restS (.var 0) 3).eval (c461.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) =
        BitVec.ofNat 64 R ∧ 1 ≤ R ∧ R ≤ 4 ∧ (len - R) % 4 = 0 := by
    have he := rest_eval (env := c461.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) (x := .var 0) (j := 2)
      (by decide)
    rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at he
    refine ⟨_, (ofNat_self _).symm, ?_⟩
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, he]
    split <;> omega
  have hdx1 : reg st.data .rdx = BitVec.ofNat 64 (len - R) := (hm.regs _ _ rdx).trans (by
    show BinOp.apply .sub .W64 ((Sym.var 0).eval _) ((restS (.var 0) 3).eval _) = _
    rw [sub_apply, h0, hR, ofNat_sub (by omega)])
  obtain ⟨t, ht⟩ : ∃ t, len - R = D0 + 4 * t := ⟨(len - R - D0) / 4, by omega⟩
  rw [hst]
  refine run4 hp h (D := len - R) (by omega) t st.data ⟨keep_leaf h hd.keep hwf hm hkp.1 hkp.2,
    (hm.regs _ _ rax).trans h0, (hm.regs _ _ rcx).trans ((cut_reg .rcx).trans hd.rcx),
    (hm.regs _ _ r9).trans ((cut_reg .r9).trans hd.r9)⟩ hdx1 (by omega) (by omega) ?_ ((hm.regs _ _ rdi).trans ?_)
    fun _ => perm_vec (hm.vregs _ _ hv)
  · rw [show reg st.data .rsi = BitVec.ofNat 64 (D0 + R) - BitVec.ofNat 64 len from (hm.regs _ _ rsi).trans (by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((Sym.var 3).eval _) ((restS (.var 0) 3).eval _))
        ((Sym.var 0).eval _) = _
      rw [sub_apply, add_apply, h0, h3, hR, BitVec.ofNat_add])]
    rw [BitVec.sub_add_comm, ← BitVec.ofNat_add, show D0 + R + 4 * t = len by omega, BitVec.sub_self]
  · rw [entry_eval h3, show len - R - 4 * t = D0 by omega]
    show gD d (p + BitVec.ofNat 64 (24 * 0)) p len w Reg64.rcx.idx + _ = _
    rw [gD_reg, hd.rcx]

/-! ## Sixteen entries at a time -/

/-- **The loop on sixteen**, with `t` turns left. -/
theorem run16 (hp : Placed code k) (h : SizePre p len w m) {D : Nat} (hD : D < len) (hD16 : len ≤ D + 16)
    (h4 : D % 16 = 0) : ∀ (t : Nat) (d : MachineData),
    Com p len w m d → reg d .rdx = BitVec.ofNat 64 D → reg d .rsi = BitVec.ofNat 64 (len - D) → 0 < t → 16 * t ≤ D →
    reg d .r8 = BitVec.ofNat 64 (16 * t + (len - D)) → reg d .rdi = p + BitVec.ofNat 64 (24 * (D - 16 * t)) →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 2950) ∧ Post w m st.data)
      ⟨d, Host.addrOf (k + 2806)⟩ := by
  have hs := h.small
  intro t
  induction t with
  | zero => intro _ _ _ _ h0; omega
  | succ t ih =>
    intro d hd hdx hsi _ hle h8 hdi
    have hwf : (c16.envAt k (gD d (p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1)))) p len w) d).WFRo :=
      cut_wf h hd.keep (by omega)
    have hM : Match (c16.envAt k (gD d (p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1)))) p len w) d) c16.S d := by
      refine cut_match h hd.keep (fun q hq => ?_) (fun q hq => ?_) fun _ hq => by cases hq
      · obtain rfl := List.mem_singleton.mp hq
        exact hdi.trans (BitVec.add_zero _).symm
      · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hq
        exact own_vec r
    have hkp := w16_keep
    simp only [Bool.and_eq_true] at hkp
    obtain ⟨hr, hrdi, hr8⟩ := w16_regs
    have h8' : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600)
        (gD d (p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1)))) p len w Reg64.r8.idx) =
          BitVec.ofNat 64 (16 * t + (len - D)) := by
      rw [add_apply, gD_reg, h8, ← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hg1 : ∀ st : MachineState, Match (c16.envAt k (gD d (p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1)))) p len w) d)
        w16.S1 st.data → Com p len w m st.data ∧ reg st.data .rdx = BitVec.ofNat 64 D := fun st hm => by
      have hg : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r9], reg st.data r = reg d r := fun r hx =>
        (hm.regs _ _ (hr r hx).2).trans (cut_reg r)
      exact ⟨⟨keep_leaf h hd.keep hwf hm hkp.1.1.2 hkp.2, (hg _ (by simp)).trans hd.rax, (hg _ (by simp)).trans hd.rcx,
        (hg _ (by simp)).trans hd.r9⟩, (hg _ (by simp)).trans hdx⟩
    refine walk_then hp w16 hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hM
      ⟨fun st ⟨hm, hc, hpc⟩ => ?_, fun st ⟨hm, _, hpc⟩ => ?_, fun st ⟨hm, hc, hpc⟩ => ?_, trivial⟩
    · have hg : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r9], reg st.data r = reg d r := fun r hx =>
        (hm.regs _ _ (hr r hx).1).trans (cut_reg r)
      have hc1 : (!(CmpOp.apply .eq .W64 (gD d (p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1)))) p len w Reg64.rsi.idx)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600)
          (gD d (p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1)))) p len w Reg64.r8.idx)))) = true := hc.1
      rw [h8', gD_reg, hsi, eq_apply] at hc1
      have ht : t ≠ 0 := fun h0 => by subst h0; simp at hc1
      have hst : st = ⟨st.data, Host.addrOf (k + 2806)⟩ := by rw [← hpc]
      rw [hst]
      refine ih st.data ⟨keep_leaf h hd.keep hwf hm hkp.1.1.1 hkp.1.2, (hg _ (by simp)).trans hd.rax,
        (hg _ (by simp)).trans hd.rcx, (hg _ (by simp)).trans hd.r9⟩ ((hg _ (by simp)).trans hdx)
        ((hg _ (by simp)).trans hsi) (by omega) (by omega) ((hm.regs _ _ hr8).trans h8') ((hm.regs _ _ hrdi).trans ?_)
      show p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1))) + BitVec.ofInt 64 384 = _
      rw [show BitVec.ofInt 64 384 = BitVec.ofNat 64 384 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * (D - 16 * (t + 1)) + 384 = 24 * (D - 16 * t) by omega]
    · obtain ⟨hd1, hdx1⟩ := hg1 st hm
      have hst : st = ⟨st.data, Host.addrOf (k + 2933)⟩ := by rw [← hpc]
      rw [hst]
      exact run464 hp h hd1 hdx1 hD
    · obtain ⟨hd1, hdx1⟩ := hg1 st hm
      have hc1 : CmpOp.apply .ult .W32 (gD d (p + BitVec.ofNat 64 (24 * (D - 16 * (t + 1)))) p len w Reg64.rsi.idx)
        (BitVec.ofNat 64 5) = false := hc.1
      rw [ult32_apply, gD_reg, hsi, BitVec.toNat_ofNat, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hc1
      have hst : st = ⟨st.data, Host.addrOf (k + 2891)⟩ := by rw [← hpc]
      rw [hst]
      exact run461 hp h hd1 hdx1 (by omega) (by omega)

/-- **From 2790**, seventeen entries or more. -/
theorem runB (hp : Placed code k) (h : SizePre p len w m) {d : MachineData} (hd : Com p len w m d) (hl : 17 ≤ len) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 2950) ∧ Post w m st.data)
      ⟨d, Host.addrOf (k + 2790)⟩ := by
  have hs := h.small
  have hwf : (cB.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d).WFRo := cut_wf h hd.keep (by omega)
  have hM : Match (cB.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) cB.S d :=
    cut_match h hd.keep (fun _ hq => by cases hq) (fun _ hq => by cases hq) fun _ hq => by cases hq
  have hkp := wB_keep
  simp only [Bool.and_eq_true] at hkp
  obtain ⟨rax, rcx, r9, rdx, rsi, rdi, r8⟩ := wB_regs
  refine walk_then hp wB hwf ⟨trivial, trivial⟩ rfl hM ⟨fun st ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hst : st = ⟨st.data, Host.addrOf (k + 2806)⟩ := by rw [← hpc]
  have h0 : (Sym.var 0).eval (cB.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) = BitVec.ofNat 64 len :=
    (cut_reg .rax).trans hd.rax
  have h2 : (Sym.var 2).eval (cB.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) = p :=
    (cut_reg .rcx).trans hd.rcx
  obtain ⟨R, hR, h1, hR4, hm4⟩ : ∃ R,
      (restS (.var 0) 15).eval (cB.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) =
        BitVec.ofNat 64 R ∧ 1 ≤ R ∧ R ≤ 16 ∧ (len - R) % 16 = 0 := by
    have he := rest_eval (env := cB.envAt k (gD d (p + BitVec.ofNat 64 (24 * 0)) p len w) d) (x := .var 0) (j := 4)
      (by decide)
    rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64)] at he
    refine ⟨_, (ofNat_self _).symm, ?_⟩
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, he]
    split <;> omega
  obtain ⟨t, ht⟩ : ∃ t, len - R = 16 * t := ⟨(len - R) / 16, by omega⟩
  rw [hst]
  refine run16 hp h (D := len - R) (by omega) (by omega) hm4 t st.data ⟨keep_leaf h hd.keep hwf hm hkp.1 hkp.2,
    (hm.regs _ _ rax).trans h0, (hm.regs _ _ rcx).trans h2, (hm.regs _ _ r9).trans ((cut_reg .r9).trans hd.r9)⟩
    ((hm.regs _ _ rdx).trans ?_) ((hm.regs _ _ rsi).trans ?_) (by omega) (by omega) ((hm.regs _ _ r8).trans ?_)
    ((hm.regs _ _ rdi).trans ?_)
  · show BinOp.apply .sub .W64 ((Sym.var 0).eval _) ((restS (.var 0) 15).eval _) = _
    rw [sub_apply, h0, hR, ofNat_sub (by omega)]
  · rw [hR, show len - (len - R) = R by omega]
  · rw [h0, show 16 * t + (len - (len - R)) = len by omega]
  · rw [h2, show 24 * (len - R - 16 * t) = 0 by omega]
    exact (BitVec.add_zero _).symm

/-- **`Witness::committed_size`'s code meets its contract**, from 2658 to 2950 of `prove_execution` placed at `k`. -/
theorem size_spec (hp : Placed code k) (h : SizePre p len w m) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 2950) ∧ Post w m st.data)
      ⟨m, Host.addrOf (k + 2658)⟩ := by
  have hs := h.small
  have hK := Keep.refl m
  have hwf : (cE.envAt k (gD m (p + BitVec.ofNat 64 (24 * 0)) p len w) m).WFRo := cut_wf h hK (by omega)
  have hM : Match (cE.envAt k (gD m (p + BitVec.ofNat 64 (24 * 0)) p len w) m) cE.S m := by
    refine cut_match h hK (fun _ hq => by cases hq) (fun _ hq => by cases hq) fun q hq i hi => ?_
    simp only [startW, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine (hK.word h (by decide) (by decide) h.ptrW hi).trans ?_
      rw [ofNat_self]
      rfl
    · exact hK.word h (by decide) (by decide) h.lenW hi
    · refine (hK.word h (by decide) (by decide) h.inputW hi).trans ?_
      rw [ofNat_self]
      rfl
  have hkp := wE_keep
  simp only [Bool.and_eq_true] at hkp
  obtain ⟨h9, ⟨a1, c1, r1⟩, a2, c2, r2, x2⟩ := wE_regs
  have hC1 : ∀ st : MachineState, Match (cE.envAt k (gD m (p + BitVec.ofNat 64 (24 * 0)) p len w) m) wE.S1 st.data →
      Com p len w m st.data := fun st hm =>
    ⟨keep_leaf h hK hwf hm hkp.1.1.1.1.2 hkp.1.2, hm.regs _ _ a1, hm.regs _ _ c1, hm.regs _ _ r1⟩
  have hC2 : ∀ st : MachineState, Match (cE.envAt k (gD m (p + BitVec.ofNat 64 (24 * 0)) p len w) m) wE.S2 st.data →
      Com p len w m st.data ∧ reg st.data .rdx = BitVec.ofNat 64 0 := fun st hm =>
    ⟨⟨keep_leaf h hK hwf hm hkp.1.1.1.2 hkp.2, hm.regs _ _ a2, hm.regs _ _ c2, hm.regs _ _ r2⟩, hm.regs _ _ x2⟩
  refine walk_then hp wE hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl hM
    ⟨fun st ⟨hm, _, hpc⟩ => ?_, fun st ⟨hm, hc, hpc⟩ => ?_, fun st ⟨hm, hc, hpc⟩ => ?_, fun st ⟨hm, hc, hpc⟩ => ?_,
      trivial⟩
  · exact .done _ ⟨hpc, keep_leaf h hK hwf hm hkp.1.1.1.1.1 hkp.1.1.2, hm.regs _ _ h9⟩
  · have hst : st = ⟨st.data, Host.addrOf (k + 2790)⟩ := by rw [← hpc]
    have hc1 : (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 17))) = true := hc.1
    rw [ult_apply, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat] at hc1
    rw [hst]
    exact runB hp h (hC1 st hm) (by omega)
  · have hst : st = ⟨st.data, Host.addrOf (k + 2891)⟩ := by rw [← hpc]
    have hc1 : (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 5))) = true := hc.2.1
    rw [ult_apply, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat] at hc1
    obtain ⟨hd, hdx⟩ := hC2 st hm
    rw [hst]
    exact run461 hp h hd hdx (by omega) rfl
  · have hst : st = ⟨st.data, Host.addrOf (k + 2933)⟩ := by rw [← hpc]
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 len))
      (BitVec.ofNat 64 0) = false := hc.2.1
    rw [eq_apply, NativeRustcX64.Sym.Lin.and_apply, BitVec.and_self] at hc1
    have hl : len ≠ 0 := fun h0 => by subst h0; simp at hc1
    obtain ⟨hd, hdx⟩ := hC2 st hm
    rw [hst]
    exact run464 hp h hd hdx (by omega)

end

end

#guard_axioms size_spec

end ProverAsm.Layout.X64.Committed
