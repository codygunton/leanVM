module

public import ProverX64V3Clmul.KeccakGkr.Skip.Copy

/-!
# An empty slot's weight copies 1 and 2 (x86-64)

Copy `c` (`c = 1`: `b18` to `b25`; `c = 2`: `b27` to `b34`) runs after the `c`-th `malloc(12800)`:
a null block to `handle_error` (`b166`, `b167`); else the block apart from the weights' words `c`
(`b19`, `b28`, which point RCX at the entries' word `c`), the vector iterations' registers (`b21`,
`b30`), the vector loop (`b22`, `b31`), the scalar iterations' registers (`b23`, `b24`; `b32`,
`b33`) and the scalar loop (`b25`, `b34`).

- `copy_run`: one copy, from its blocks' runs; the two copies have the same shape.
- `copy1_run`, `copy2_run`: its two instances.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (pc_cond_false pc_cond_true)

public section
variable [Host] {Rd Wr : BitVec 64 → Prop} {k : Nat}

omit [Host] in
/-- `KeepsBut` for three registers. -/
theorem all_ne3 {a b c r : Reg64} (h1 : r ≠ a) (h2 : r ≠ b) (h3 : r ≠ c) :
    [a, b, c].all (· != r) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨bne_of_ne h1, bne_of_ne h2, bne_of_ne h3⟩

/-- **A weight copy from its blocks' runs**: from the null test `bT` at `kT` after `malloc(12800)`,
RAX the block `buf` and RBX the weights `W` (`1600` entries of `24` bytes): a null block to
`handle_error` through the `c`-th failure block; else the block is apart from the weights (`bO`,
RCX `W + o`), and its `1600` words become word `o / 8` of the entries (`bR` to `bL`), to `kE`;
memory changed only in the block, RCX, RDX and RSI clobbered. -/
theorem copy_run (hp : Placed code k) {c o q : Nat} (hc : c < 3) (ho0 : 0 < o) (ho : o ≤ 16)
    (hq : q = 72 + o)
    {bT bO bR bV bS1 bS2 bL : List Directive} {kT kO kR kV kS1 kS2 kL kE : Nat}
    {ST SO SR SV SS1 SS2 SL : SState} {xT xO xR xS1 xS2 : Exit} {lT lO lV lL : Label}
    (hkT : bT.IsInfixAt Host.prog kT) (hrT : exec bT noS = some (ST, xT))
    (hoT : xT = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)) lT ∧
      ST.mem = [] ∧ KeepsBut ST [])
    (hlT : Kraken.Labels.label! lT =
      Host.addrOf (k + [b165Offset, b166Offset, b167Offset].getD c 0))
    (hnT : kT + bT.length = kO)
    (hkO : bO.IsInfixAt Host.prog kO) (hrO : exec bO noS = some (SO, xO))
    (hoO : xO = .cond (overlapC o) lO ∧ SO.mem = [] ∧
      SO.reg .rcx = some (.bin .add .W64 (.reg .rbx) (.lit o)) ∧ KeepsBut SO [.rcx, .rdx, .rsi])
    (hlO : Kraken.Labels.label! lO = Host.addrOf kR)
    (hkR : bR.IsInfixAt Host.prog kR) (hrR : exec bR noS = some (SR, xR))
    (hoR : xR = .fall ∧ SR.mem = [] ∧ SR.reg .rdx = some (.lit 12) ∧ KeepsBut SR [.rdx])
    (hnR : kR + bR.length = kV)
    (hkV : bV.IsInfixAt Host.prog kV)
    (hrV : exec bV (vecS .rcx .rdx) = some (SV, .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 16) (.reg .rdx)) (.lit 1596))) lV))
    (hlV : Kraken.Labels.label! lV = Host.addrOf kV)
    (hmV : SV.mem = v13.out.mem) (hpV : SV.reg .rcx = some (.ptr 0 384))
    (hiV : SV.reg .rdx = some (.bin .add .W64 (.lit 16) (.reg .rdx)))
    (hkpV : ∀ r ∈ allRegs, r ≠ .rcx → r ≠ .rdx → SV.reg r = (vecS .rcx .rdx).reg r)
    (hnV : kV + bV.length = kS1)
    (hkS1 : bS1.IsInfixAt Host.prog kS1) (hrS1 : exec bS1 noS = some (SS1, xS1))
    (hoS1 : xS1 = .fall ∧ SS1.mem = [] ∧ SS1.reg .rcx = some (.lit 1584) ∧ KeepsBut SS1 [.rcx])
    (hnS1 : kS1 + bS1.length = kS2)
    (hkS2 : bS2.IsInfixAt Host.prog kS2) (hrS2 : exec bS2 noS = some (SS2, xS2))
    (hoS2 : xS2 = .fall ∧ SS2.mem = [] ∧
      SS2.reg .rcx = some (.bin .add .W64 (.lit 3) (.reg .rcx)) ∧
      SS2.reg .rdx = some (.bin .add .W64 (.lit q) (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
        (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))) (.lit 8)))) ∧
      KeepsBut SS2 [.rcx, .rdx])
    (hnS2 : kS2 + bS2.length = kL)
    (hkL : bL.IsInfixAt Host.prog kL)
    (hrL : exec bL (scaS 72) = some (SL, .cond (.not (.cmp .eq .W64
      (.bin .add .W64 (.lit 4) (.reg .rcx)) (.lit 1603))) lL))
    (hlL : Kraken.Labels.label! lL = Host.addrOf kL)
    (hmL : SL.mem = s16.out.mem) (houtL : ScaOut 72 SL) (hnL : kL + bL.length = kE)
    {F W buf : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf kT) (hrsp : rspOf st.data = F)
    (hfrM : Mapped st.data.dmem (F - 8#64) 33896) (hfrN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64)
    (hrax : reg st.data .rax = buf) (hrbx : reg st.data .rbx = W)
    (hWM : Mapped st.data.dmem W 38400) (hWN : NoWrap W 38400)
    (hnull : buf = 0 → Host.refuses)
    (hbuf : buf ≠ 0 → Mapped st.data.dmem buf 12800 ∧ NoWrap buf 12800 ∧ Apart W 38400 buf 12800)
    (hFr : ∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p)
    (hWR : ∀ p, InRange W 38400 p → Rd p) (hBR : buf ≠ 0 → ∀ p, InRange buf 12800 p → Rd p ∧ Wr p) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ (buf = 0 ∧ VecExit st') ∨ (buf ≠ 0 ∧
      st'.pc = Host.addrOf kE ∧
      (∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → reg st'.data r = reg st.data r) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange buf 12800) ∧
      (∀ e < 1600, WordAt st'.data.dmem (buf + BitVec.ofNat 64 (8 * e)) 8
        (wordOf st.data.dmem (W + BitVec.ofNat 64 (o + 24 * e)) 8)) ∧
      st'.data.df = st.data.df)) st := by
  subst hq
  have hWn := hWN
  unfold NoWrap at hWn
  have hsrcN : NoWrap (W + BitVec.ofNat 64 o) 38384 := noWrap_win hWN (by omega) (by omega)
  -- `bT`: a null block.
  obtain ⟨hx1, hmem1, hk1⟩ := hoT
  refine exec_atAF hkT hrT (noS_wf st.data) (fun _ h ↦ by rw [hx1] at h; cases h) (envIn_regs trivial) hpc
    (noS_match st.data) fun st1 hm1 hpc1 ↦ ?_
  rw [hx1] at hpc1
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq (noS_wf _) hmem1
  have hreg1 : ∀ r, reg st1.data r = reg st.data r := fun r ↦ noS_reg hm1 hk1 rfl
  have hc1 : (BinOp.apply .and .W64 buf buf == 0#64) = decide (buf = 0) := by
    by_cases h : buf = 0
    · simp [BinOp.apply, h]
    · simp [BinOp.apply]
      rfl
  by_cases hb0 : buf = 0
  · have hpc1 : st1.pc = Host.addrOf (k + [b165Offset, b166Offset, b167Offset].getD c 0) := by
      rw [← hlT]
      refine pc_cond_true hpc1 ?_
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
      rw [show (Env.ofMachine st.data []).regs .rax = buf from hrax, hc1]
      simp [hb0]
    exact (alloc_fail hp hc hpc1 ((hreg1 .rsp).trans hrsp) (by rw [hd1]; exact hfrM) hfrN hFr (hnull hb0)).monoR
      fun _ h ↦ .inl ⟨hb0, h⟩
  obtain ⟨hbM, hbN, hap⟩ := hbuf hb0
  have hBR := hBR hb0
  have hbn := hbN
  unfold NoWrap at hbn
  have hap' := hap
  unfold Apart at hap'
  have hpc1 : st1.pc = Host.addrOf kO := by
    refine (pc_cond_false hpc1 ?_).trans (by rw [hnT])
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
    rw [show (Env.ofMachine st.data []).regs .rax = buf from hrax, hc1]
    simpa using hb0
  -- `bO`: the block apart from the weights' words `o / 8`; RCX the first of them.
  obtain ⟨hx2, hmem2, hrcx2, hk2⟩ := hoO
  refine exec_atAF hkO hrO (noS_wf st1.data) (fun _ h ↦ by rw [hx2] at h; cases h) (envIn_regs trivial) hpc1
    (noS_match st1.data) fun st2 hm2 hpc2 ↦ ?_
  rw [hx2] at hpc2
  have hra : (Env.ofMachine st1.data []).regs .rax = buf := (hreg1 .rax).trans hrax
  have hrb : (Env.ofMachine st1.data []).regs .rbx = W := (hreg1 .rbx).trans hrbx
  have hpc2 : st2.pc = Host.addrOf kR := by
    rw [← hlO]
    refine pc_cond_true hpc2 ?_
    simp only [overlapC, SBool.eval, Sym.eval, show o ≠ 0 by omega, ↓reduceIte, hra, hrb]
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, setb_and]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult]
    rcases hap' with h | h
    · -- The block above the weights: not below their end.
      rw [toNat_add_ofNat W (38384 + o) (by omega)]
      simp only [show ¬ buf.toNat < W.toNat + (38384 + o) by omega, decide_false, Bool.false_and,
        Bool.not_false]
    · -- The block below the weights: its end not above their word `o / 8`.
      rw [toNat_add_ofNat W o (by omega), show (12800#64 : BitVec 64) = BitVec.ofNat 64 12800 from rfl,
        toNat_add_ofNat buf 12800 (by omega)]
      simp only [show ¬ W.toNat + o < buf.toNat + 12800 by omega, decide_false, Bool.and_false,
        Bool.not_false]
  have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq (noS_wf _) hmem2).trans hd1
  have hreg2 : ∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → reg st2.data r = reg st.data r :=
    fun r h1 h2 h3 ↦ (noS_reg hm2 hk2 (all_ne3 h1 h2 h3)).trans (hreg1 r)
  have hrcx2' : reg st2.data .rcx = W + BitVec.ofNat 64 o := by
    rw [NativeRustcX64.reg, hm2.regs .rcx _ hrcx2]
    show BinOp.apply .add .W64 ((Env.ofMachine st1.data []).regs .rbx) (BitVec.ofNat 64 o) = _
    rw [hrb]
    simp only [BinOp.apply, low_W64, ext_W64]
  -- `bR`: the vector iterations' index.
  obtain ⟨hx3, hmem3, hrdx3, hk3⟩ := hoR
  refine exec_atAF hkR hrR (noS_wf st2.data) (fun _ h ↦ by rw [hx3] at h; cases h) (envIn_regs trivial) hpc2
    (noS_match st2.data) fun st3 hm3 hpc3 ↦ ?_
  rw [hx3] at hpc3
  have hd3 : st3.data.dmem = st.data.dmem := (hm3.dmem_eq (noS_wf _) hmem3).trans hd2
  have hreg3' : ∀ r, r ≠ .rdx → reg st3.data r = reg st2.data r := fun r h ↦
    noS_reg hm3 hk3 (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact bne_of_ne h)
  have hreg3 : ∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → reg st3.data r = reg st.data r :=
    fun r h1 h2 h3 ↦ (hreg3' r h2).trans (hreg2 r h1 h2 h3)
  have hrdx3' : reg st3.data .rdx = BitVec.ofNat 64 (12 + 16 * 0) := by
    rw [NativeRustcX64.reg, hm3.regs .rdx _ hrdx3]; rfl
  have hrcx3 : reg st3.data .rcx = W + BitVec.ofNat 64 o + BitVec.ofNat 64 (384 * 0) := by
    rw [hreg3' .rcx (by decide), hrcx2', BitVec.add_zero]
  -- `bV`: the vector iterations.
  refine (vec_loop (d0 := st.data.dmem) hkV hrV hlV hmV hpV hiV hkpV (by decide) (by decide)
    (noWrap_win hWN (by omega) (by omega)) (by unfold NoWrap at hbN ⊢; omega)
    (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (fun p h ↦ hWR p (rng_sub (by omega) (by decide) h)) (fun p h ↦ hBR p (by unfold InRange at h ⊢; omega)) 98 0 rfl st3
    (hpc3.trans (by rw [hnR])) hrcx3 hrdx3'
    ((hreg3 .rax (by decide) (by decide) (by decide)).trans hrax)
    (by rw [hd3]; exact mapped_win hWM (by omega)) (by rw [hd3]; exact fun x hx ↦ hbM x (by omega))
    (fun a ha ↦ by rw [hd3]) (fun e he ↦ absurd he (by omega))).bindR
    fun st4 ⟨hpc4, hrcx4, hrdx4, hreg4, hk4, hso4, hw4, hdf4⟩ ↦ ?_
  -- `bS1`, `bS2`: the scalar iterations' registers.
  obtain ⟨hx5, hmem5, hrcx5, hk5⟩ := hoS1
  refine exec_atAF hkS1 hrS1 (noS_wf st4.data) (fun _ h ↦ by rw [hx5] at h; cases h) (envIn_regs trivial)
    (hpc4.trans (by rw [hnV])) (noS_match st4.data) fun st5 hm5 hpc5 ↦ ?_
  rw [hx5] at hpc5
  obtain ⟨hx6, hmem6, hrcx6, hrdx6, hk6⟩ := hoS2
  refine exec_atAF hkS2 hrS2 (noS_wf st5.data) (fun _ h ↦ by rw [hx6] at h; cases h) (envIn_regs trivial)
    (hpc5.trans (by rw [hnS1])) (noS_match st5.data) fun st6 hm6 hpc6 ↦ ?_
  rw [hx6] at hpc6
  have hd6 : st6.data.dmem = st4.data.dmem :=
    (hm6.dmem_eq (noS_wf _) hmem6).trans (hm5.dmem_eq (noS_wf _) hmem5)
  have hreg6 : ∀ r, r ≠ .rcx → r ≠ .rdx → reg st6.data r = reg st4.data r := fun r h1 h2 ↦
    (noS_reg hm6 hk6 (all_ne2 h1 h2)).trans (noS_reg hm5 hk5 (by
      simp only [List.all_cons, List.all_nil, Bool.and_true]; exact bne_of_ne h1))
  have hrcx5' : reg st5.data .rcx = BitVec.ofNat 64 1584 := by
    rw [NativeRustcX64.reg, hm5.regs .rcx _ hrcx5]; rfl
  have hrbx5 : reg st5.data .rbx = W := (noS_reg hm5 hk5 (by decide)).trans
    ((hreg4 .rbx (by decide) (by decide)).trans
      ((hreg3 .rbx (by decide) (by decide) (by decide)).trans hrbx))
  have hrcx6' : reg st6.data .rcx = BitVec.ofNat 64 (1587 + 4 * 0) := by
    rw [NativeRustcX64.reg, hm6.regs .rcx _ hrcx6]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 3) (reg st5.data .rcx) = _
    simp only [BinOp.apply, low_W64, ext_W64, hrcx5']
    rfl
  have hrdx6' : reg st6.data .rdx = W + BitVec.ofNat 64 o + BitVec.ofNat 64 (24 * (1584 + 4 * 0) + 72) := by
    rw [NativeRustcX64.reg, hm6.regs .rdx _ hrdx6]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 (72 + o)) (BinOp.apply .add .W64 (reg st5.data .rbx)
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg st5.data .rcx)
        (BinOp.apply .mul .W64 (reg st5.data .rcx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))) = _
    simp only [BinOp.apply, low_W64, ext_W64, hrcx5', hrbx5]
    rw [show (1584#64 + 1584#64 * 2#64) * 8#64 = BitVec.ofNat 64 38016 from rfl,
      show 24 * (1584 + 4 * 0) + 72 = 72 + 38016 from rfl, BitVec.ofNat_add, BitVec.ofNat_add]
    ac_rfl
  have hrax6 : reg st6.data .rax = buf := (hreg6 .rax (by decide) (by decide)).trans
    ((hreg4 .rax (by decide) (by decide)).trans
      ((hreg3 .rax (by decide) (by decide) (by decide)).trans hrax))
  -- `bL`: the scalar iterations.
  refine (sca_loop (d0 := st.data.dmem) hkL hrL hlL hmL houtL hsrcN hbN
    (by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (fun p h ↦ hWR p (rng_sub (by omega) (by decide) h)) hBR 3 0 rfl st6
    (hpc6.trans (by rw [hnS2])) hrdx6' hrcx6' hrax6
    (by rw [hd6]; exact fun x hx ↦ hk4 _ (hd3 ▸ mapped_win hWM (o := o) (l := 38384) (by omega) x hx))
    (by rw [hd6]; exact fun x hx ↦ hk4 _ (hd3 ▸ hbM x hx))
    (by rw [hd6]; simpa using hso4) (by rw [hd6]; exact hw4)).monoR
    fun st7 ⟨hpc7, hreg7, hk7, hso7, hw7, hdf7⟩ ↦
      .inr ⟨hb0, ?_, fun r h1 h2 h3 ↦ ?_, ?_, hso7, fun e he ↦ ?_, ?_⟩
  · rw [hpc7, hnL]
  · rw [hreg7 r h1 h2 h3, hreg6 r h1 h2, hreg4 r h1 h2, hreg3 r h1 h2 h3]
  · intro a ha
    rw [← hd3] at ha
    exact hk7 a (by rw [hd6]; exact hk4 a ha)
  · have h := hw7 e he
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  · exact hdf7.trans (hm6.df.trans (hm5.df.trans (hdf4.trans (hm3.df.trans (hm2.df.trans hm1.df)))))

theorem label_18_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_18" = Host.addrOf (k + b166Offset) :=
  hp.label (j := b166Offset) (by decide +kernel)
theorem label_21_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_21" = Host.addrOf (k + b21Offset) :=
  hp.label (j := b21Offset) (by decide +kernel)
theorem label_22_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_22" = Host.addrOf (k + b22Offset) :=
  hp.label (j := b22Offset) (by decide +kernel)
theorem label_25_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_25" = Host.addrOf (k + b25Offset) :=
  hp.label (j := b25Offset) (by decide +kernel)
theorem label_27_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_27" = Host.addrOf (k + b167Offset) :=
  hp.label (j := b167Offset) (by decide +kernel)
theorem label_30_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_30" = Host.addrOf (k + b30Offset) :=
  hp.label (j := b30Offset) (by decide +kernel)
theorem label_31_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_31" = Host.addrOf (k + b31Offset) :=
  hp.label (j := b31Offset) (by decide +kernel)
theorem label_34_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_34" = Host.addrOf (k + b34Offset) :=
  hp.label (j := b34Offset) (by decide +kernel)

/-- The statement of `copy_run` for copy `c` from `b{kT}`: after `malloc(12800)`, RAX the block
`buf` and RBX the weights `W`, the exit of a failed `Vec` allocation if `buf` is null, or the block holds word `c` of the entries, at `kE`. -/
abbrev CopyGoal (Rd Wr : BitVec 64 → Prop) (c kT kE : Nat) : Prop :=
  ∀ {F W buf : BitVec 64} {st : MachineState},
    st.pc = Host.addrOf kT → rspOf st.data = F →
    Mapped st.data.dmem (F - 8#64) 33896 → (F - 8#64).toNat + 33896 ≤ 2 ^ 64 →
    reg st.data .rax = buf → reg st.data .rbx = W →
    Mapped st.data.dmem W 38400 → NoWrap W 38400 →
    (buf = 0 → Host.refuses) →
    (buf ≠ 0 → Mapped st.data.dmem buf 12800 ∧ NoWrap buf 12800 ∧ Apart W 38400 buf 12800) →
    (∀ p, InRange (F - 8#64) 33896 p → Rd p ∧ Wr p) → (∀ p, InRange W 38400 p → Rd p) → (buf ≠ 0 → ∀ p, InRange buf 12800 p → Rd p ∧ Wr p) →
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ (buf = 0 ∧ VecExit st') ∨ (buf ≠ 0 ∧
      st'.pc = Host.addrOf kE ∧
      (∀ r, r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → reg st'.data r = reg st.data r) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange buf 12800) ∧
      (∀ e < 1600, WordAt st'.data.dmem (buf + BitVec.ofNat 64 (8 * e)) 8
        (wordOf st.data.dmem (W + BitVec.ofNat 64 (8 * c + 24 * e)) 8)) ∧
      st'.data.df = st.data.df)) st

/-- **Copy `1`** (`b18` to `b25`), to `b26`. -/
theorem copy1_run (hp : Placed code k) : CopyGoal Rd Wr 1 (k + b18Offset) (k + b26Offset) := by
  intro F W buf st hpc hrsp hfrM hfrN hrax hrbx hWM hWN hnull hbuf hFr hWR hBR
  obtain ⟨hxV, hpV, hiV, hkV⟩ := v22_out
  obtain ⟨hxL, houtL⟩ := s25_out
  exact copy_run hp (c := 1) (o := 8) (q := 80) (by decide) (by decide) (by decide) rfl
    (b18_in_code.trans hp.1 (by decide)) i18.run i18_out (label_18_eq hp)
    (by rw [Nat.add_assoc, b18_next]) (b19_in_code.trans hp.1 (by decide)) i19.run i19_out
    (label_21_eq hp) (b21_in_code.trans hp.1 (by decide)) i21.run i21_out
    (by rw [Nat.add_assoc, b21_next]) (b22_in_code.trans hp.1 (by decide)) (hxV ▸ v22.run)
    (label_22_eq hp) (v22_mem) hpV hiV hkV (by rw [Nat.add_assoc, b22_next])
    (b23_in_code.trans hp.1 (by decide)) i23.run i23_out (by rw [Nat.add_assoc, b23_next])
    (b24_in_code.trans hp.1 (by decide)) i24.run i24_out (by rw [Nat.add_assoc, b24_next])
    (b25_in_code.trans hp.1 (by decide)) (hxL ▸ s25.run) (label_25_eq hp) s25_mem houtL
    (by rw [Nat.add_assoc, b25_next]) hpc hrsp hfrM hfrN hrax hrbx hWM hWN hnull hbuf hFr hWR hBR

/-- **Copy `2`** (`b27` to `b34`), to `b35`. -/
theorem copy2_run (hp : Placed code k) : CopyGoal Rd Wr 2 (k + b27Offset) (k + b35Offset) := by
  intro F W buf st hpc hrsp hfrM hfrN hrax hrbx hWM hWN hnull hbuf hFr hWR hBR
  obtain ⟨hxV, hpV, hiV, hkV⟩ := v31_out
  obtain ⟨hxL, houtL⟩ := s34_out
  exact copy_run hp (c := 2) (o := 16) (q := 88) (by decide) (by decide) (by decide) rfl
    (b27_in_code.trans hp.1 (by decide)) i27.run i27_out (label_27_eq hp)
    (by rw [Nat.add_assoc, b27_next]) (b28_in_code.trans hp.1 (by decide)) i28.run i28_out
    (label_30_eq hp) (b30_in_code.trans hp.1 (by decide)) i30.run i30_out
    (by rw [Nat.add_assoc, b30_next]) (b31_in_code.trans hp.1 (by decide)) (hxV ▸ v31.run)
    (label_31_eq hp) (v31_mem) hpV hiV hkV (by rw [Nat.add_assoc, b31_next])
    (b32_in_code.trans hp.1 (by decide)) i32.run i32_out (by rw [Nat.add_assoc, b32_next])
    (b33_in_code.trans hp.1 (by decide)) i33.run i33_out (by rw [Nat.add_assoc, b33_next])
    (b34_in_code.trans hp.1 (by decide)) (hxL ▸ s34.run) (label_34_eq hp) s34_mem houtL
    (by rw [Nat.add_assoc, b34_next]) hpc hrsp hfrM hfrN hrax hrbx hWM hWN hnull hbuf hFr hWR hBR

end

end ProverX64V3Clmul.KeccakGkr.Skip
