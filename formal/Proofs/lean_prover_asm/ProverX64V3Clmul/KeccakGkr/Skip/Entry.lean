module

public import ProverX64V3Clmul.KeccakGkr.Skip.EntryExec
public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverX64V3Clmul.KeccakGkr.Skip.Calls
public import ProverX64V3Clmul.KeccakGkr.Skip.Conf
public import ProverX64V3Clmul.Pool.GPowers.Ends
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# Closure1's entry: the prologue, the stack probe and `__tls_get_addr` (x86-64)

From Closure1's entry `m`, RSP `r` (`8` modulo `16`): the six pushes from `r - 48`, the frame's base
`frm m` (`r - 48` aligned down to `32`, less `33888`), between `33944` and `33960` below `r`, the
stack probe's nine stores, the claim's end at `frm m + 248`, and the call of `__tls_get_addr` on
`WORKER_ID`'s `tls_index` with RSP `frm m - 8`.

- `frm_toNat`: the frame's place.
- `b0_run`: the pushes and the probe's first store, to `b1`.
- `probe_loop`: the probe's eight pages, to `b2`.
- `entry_call`: from the entry to the call of `__tls_get_addr` (`AtTls`), in any run that may write the stack; `AtTls.back`: its return (`AtSlot`).
- `entry_run`: from the entry to `b3` in the program's own run, with the runtime's effect a `Frame`
  on the entry's stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverX64V3Clmul.Pool (exec_at_ro)

@[expose] public section

/-- The frame's base: `RSP - 48` aligned down to `32`, less `33888`. -/
def frm (m : MachineData) : BitVec 64 := ((rspOf m - 48#64) &&& BitVec.ofNat 64 M32) - 33888#64

/-- The six pushes below the entry's RSP. -/
structure Saves (m : MachineData) (d : DataMem) : Prop where
  rbp : WordAt d (rspOf m - 8#64) 8 (reg m .rbp).toNat
  r15 : WordAt d (rspOf m - 16#64) 8 (reg m .r15).toNat
  r14 : WordAt d (rspOf m - 24#64) 8 (reg m .r14).toNat
  r13 : WordAt d (rspOf m - 32#64) 8 (reg m .r13).toNat
  r12 : WordAt d (rspOf m - 40#64) 8 (reg m .r12).toNat
  rbx : WordAt d (rspOf m - 48#64) 8 (reg m .rbx).toNat

end

public section

/-- Aligning down to `32`. -/
theorem toNat_and_m32 (a : BitVec 64) :
    (a &&& BitVec.ofNat 64 M32).toNat = a.toNat - a.toNat % 32 := by
  have lo : ∀ i < 5, (BitVec.ofNat 64 M32).getLsbD i = false := by decide
  have hiB : ∀ i < 64, 5 ≤ i → (BitVec.ofNat 64 M32).getLsbD i = true := by decide
  have e : a &&& BitVec.ofNat 64 M32 = (a >>> 5) <<< 5 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 5
    · simp [h, lo i h]
    · simp [h, show 5 + (i - 5) = i by omega, hiB i hi (by omega), hi]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The frame's place**: `32`-aligned, `33944` or `33960` bytes below the entry's RSP. -/
theorem frm_toNat {m : MachineData} (h : 33968 ≤ (rspOf m).toNat) (hal : (rspOf m).toNat % 16 = 8) :
    (frm m).toNat % 32 = 0 ∧ (frm m).toNat + 33944 ≤ (rspOf m).toNat ∧
      (rspOf m).toNat ≤ (frm m).toNat + 33960 := by
  have h48 : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
  have hm := toNat_and_m32 (rspOf m - 48#64)
  rw [h48] at hm
  have hf : (frm m).toNat = (rspOf m).toNat - 48 - ((rspOf m).toNat - 48) % 32 - 33888 := by
    unfold frm
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; simp; omega), hm]
    simp
  omega

/-- A run's writes lie in its environment's regions, when each write lies in its region. -/
theorem written_in [Kraken.Labels] {env : Env} {S : SState} {a : BitVec 64}
    (hsz : ∀ w ∈ S.mem, ∀ b sz, env.regions[w.r]? = some (b, sz) → w.off + w.n ≤ sz)
    (h : Written env S a) : ∃ w ∈ S.mem, ∃ (b : BitVec 64) (sz : Nat),
      env.regions[w.r]? = some (b, sz) ∧ InRange b sz a := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  refine ⟨w, hw, b, sz, hb, ?_⟩
  have := hsz w hw b sz hb
  unfold InRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
  omega

theorem mapped_congr' {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) : Mapped d' a n := fun i hi ↦ hk _ (h i hi)

/-- The pushes, in a memory equal on their `48` bytes. -/
theorem Saves.of_same {m : MachineData} {d d' : DataMem} (h : Saves m d)
    (hn : 48 ≤ (rspOf m).toNat)
    (he : ∀ p, InRange (rspOf m - 48#64) 48 p → d'.get? p = d.get? p) : Saves m d' := by
  have hw : ∀ {o : Nat} {v : Nat}, 8 ≤ o → o ≤ 48 → WordAt d (rspOf m - BitVec.ofNat 64 o) 8 v →
      WordAt d' (rspOf m - BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 hw ↦
    hw.of_agree fun i hi ↦ he _ (by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by bv_omega)]
      bv_omega)
  exact ⟨hw (o := 8) (by omega) (by omega) h.rbp, hw (o := 16) (by omega) (by omega) h.r15,
    hw (o := 24) (by omega) (by omega) h.r14, hw (o := 32) (by omega) (by omega) h.r13,
    hw (o := 40) (by omega) (by omega) h.r12, hw (o := 48) (by omega) (by omega) h.rbx⟩

/-- Two ranges, the second's bytes none in the first, are apart. -/
theorem apart_of_not_inRange {a b : BitVec 64} {N n : Nat} (ha : a.toNat + N ≤ 2 ^ 64)
    (hN : 0 < N) (hn : 0 < n)
    (h : ∀ i < n, ¬ InRange a N (b + BitVec.ofNat 64 i)) : Apart a N b n := by
  unfold Apart
  by_contra hc
  by_cases hab : a.toNat ≤ b.toNat
  · refine h 0 hn ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff ha, BitVec.add_zero]
    omega
  · refine h (a.toNat - b.toNat) (by omega) ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega

/-- Bytes of the stack `StackOk` maps. -/
theorem stk_mapped {m : MachineData} {S : Nat} (hst : StackOk m S) {a : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - S ≤ a.toNat) (h2 : a.toNat + n ≤ (rspOf m).toNat) :
    Mapped m.dmem a n := fun i hi ↦ by
  have hS := hst.1
  have := hst.2.2 (a.toNat + i - ((rspOf m).toNat - S)) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (a.toNat + i - ((rspOf m).toNat - S)) =
    a + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      have := a.isLt
      have := (rspOf m).isLt
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega] at this

end

public section
variable [Host] {C : Conf} {k : Nat}

theorem b0_at (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by decide)
theorem b1_at (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by decide)
theorem b2_at (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by decide)

/-- **The pushes and the probe's first store** (`b0`): from the entry, RSP `frm m + 33856`, R11
`32768` below it, RBP the pushed RBP's address, the other registers kept; the pushes in place
(`Saves`), memory changed only from `frm m - 8` to the entry's RSP. -/
theorem b0_run (hp : Placed code k) {m : MachineData} {S : Nat} (hst : StackOk m S)
    (hS : closure1Frame ≤ S) (hal : (rspOf m).toNat % 16 = 8) (hCs : ∀ p, scratchRet m S p → C.Rd p ∧ C.Wr p) :
    Eventually C.tr (fun st ↦ st.pc = Host.addrOf (k + b1Offset) ∧
      reg st.data .rsp = frm m - 8#64 + BitVec.ofNat 64 33864 ∧
      reg st.data .r11 = frm m - 8#64 + BitVec.ofNat 64 1096 ∧
      reg st.data .rbp = rspOf m - 8#64 ∧
      (∀ r, r ≠ .rsp → r ≠ .r11 → r ≠ .rbp → reg st.data r = reg m r) ∧
      Saves m st.data.dmem ∧ Kept m.dmem st.data.dmem ∧
      SameOutside m.dmem st.data.dmem (InRange (frm m - 8#64) ((rspOf m).toNat - (frm m).toNat + 8)) ∧
      st.data.df = m.df) ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  rw [show closure1Frame = 33968 from rfl] at hS
  have hS0 := hst.1
  have htop := hst.2.1
  obtain ⟨hF32, hF1, hF2⟩ := frm_toNat (m := m) (by omega) hal
  set F := frm m with hFdef
  set r := rspOf m with hr
  have hr48 : (r - 48#64).toNat = r.toNat - 48 := by bv_omega
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := by bv_omega
  let env0 := Env.ofMachine m [(r - 48#64, 48), (F - 8#64, 33896)]
  have hwf : env0.WF := by
    refine Env.wf_of ⟨⟨stk_mapped hst (a := r - 48#64) (n := 48) (by rw [← hr]; omega) (by rw [← hr]; omega),
      show NoWrap (r - 48#64) 48 by unfold NoWrap; omega⟩,
      ⟨stk_mapped hst (a := F - 8#64) (n := 33896) (by rw [← hr]; omega) (by rw [← hr]; omega),
      show NoWrap (F - 8#64) 33896 by unfold NoWrap; omega⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    simp only [List.mem_singleton] at he
    subst he
    show Apart (r - 48#64) 48 (F - 8#64) 33896
    unfold Apart
    omega
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  have hm : Match env0 e0S m := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show r = r - 48#64 + BitVec.ofInt 64 48
      rw [show BitVec.ofInt 64 48 = 48#64 from hz 48]
      exact (BitVec.sub_add_cancel _ _).symm
    · show ((r - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 32 =
        F - 8#64 + BitVec.ofInt 64 33864
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero,
        show BitVec.ofInt 64 33864 = BitVec.ofNat 64 33864 from hz 33864, hFdef]
      unfold frm
      generalize (r - 48#64) &&& BitVec.ofNat 64 M32 = X
      bv_omega
  obtain ⟨hx, hmem, hrsp, hr11, hrbp, hkeep⟩ := q0_out
  have hC48 : ∀ p, InRange (r - 48#64) 48 p → C.Rd p ∧ C.Wr p := fun p h ↦ hCs p (by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
    rw [scratchRet_iff hS0 htop, ← hr]
    omega)
  have hCF : ∀ p, InRange (F - 8#64) 33896 p → C.Rd p ∧ C.Wr p := fun p h ↦ hCs p (by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
    rw [scratchRet_iff hS0 htop, ← hr]
    omega)
  refine exec_atCF (b0_at hp) q0.run hwf (fun _ h ↦ by rw [hx] at h; cases h)
    (envIn_regs ⟨⟨wr_all (fun p h ↦ (hC48 p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hC48 p h).2) (Nat.le_refl _) (by decide))⟩,
      ⟨wr_all (fun p h ↦ (hCF p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCF p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) rfl hm
    fun st hm1 hpc1 ↦ .done _ ⟨?_, ?_, ?_, ?_, fun r' h1 h2 h3 ↦ ?_, ?_, hm1.kept hwf, ?_, hm1.df⟩
  · rw [hx] at hpc1
    exact hpc1.trans (by rw [Nat.add_assoc, b0_next])
  · rw [NativeRustcX64.reg, hm1.regs .rsp _ hrsp]
    show ((r - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 32 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hFdef]
    unfold frm
    generalize (r - 48#64) &&& BitVec.ofNat 64 M32 = X
    bv_omega
  · rw [NativeRustcX64.reg, hm1.regs .r11 _ hr11]
    show ((r - 48#64 + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 M32) - BitVec.ofNat 64 32 -
      BitVec.ofNat 64 32768 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hFdef]
    unfold frm
    generalize (r - 48#64) &&& BitVec.ofNat 64 M32 = X
    bv_omega
  · rw [NativeRustcX64.reg, hm1.regs .rbp _ hrbp]
    show r - 48#64 + BitVec.ofInt 64 40 = _
    rw [show BitVec.ofInt 64 40 = 40#64 from hz 40]
    bv_omega
  · rw [NativeRustcX64.reg, hm1.regs r' _ (hkeep r' (mem_allRegs r') h1 h2 h3)]
    rfl
  · have hw : ∀ (o : Nat) (x : Reg64), o + 8 ≤ 48 →
        (∀ j < 8, findWrite 0 (o + j) q0.out.mem = some (.reg x, j)) →
        WordAt st.data.dmem (r - 48#64 + BitVec.ofNat 64 o) 8 (reg m x).toNat := fun o x ho hf ↦
      ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt (hm1.bytesAt_write (r := 0) rfl ho hf)
    have ha : ∀ o : Nat, o ≤ 48 → r - 48#64 + BitVec.ofNat 64 o = r - BitVec.ofNat 64 (48 - o) :=
      fun o ho ↦ by bv_omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hw 40 .rbp (by omega) (by rw [hmem]; decide)
      rwa [ha 40 (by omega)] at this
    · have := hw 32 .r15 (by omega) (by rw [hmem]; decide)
      rwa [ha 32 (by omega)] at this
    · have := hw 24 .r14 (by omega) (by rw [hmem]; decide)
      rwa [ha 24 (by omega)] at this
    · have := hw 16 .r13 (by omega) (by rw [hmem]; decide)
      rwa [ha 16 (by omega)] at this
    · have := hw 8 .r12 (by omega) (by rw [hmem]; decide)
      rwa [ha 8 (by omega)] at this
    · have := hw 0 .rbx (by omega) (by rw [hmem]; decide)
      rwa [BitVec.add_zero] at this
  · intro p hp
    refine hm1.get?_mem0 hwf fun hW ↦ hp ?_
    obtain ⟨w, -, b, sz, hb, hin⟩ := written_in (fun w hw b sz hb ↦ by
      rw [hmem] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [env0, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨-, rfl⟩ := hb <;> decide) hW
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    generalize w.r = rg at hb
    have hrg : rg < 2 := (List.getElem?_eq_some_iff.mp hb).1
    rcases (show rg = 0 ∨ rg = 1 by omega) with rfl | rfl <;>
      simp only [env0, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;>
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin <;> omega


theorem label_1_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_1" = Host.addrOf (k + b1Offset) :=
  hp.label (j := b1Offset) (by decide +kernel)

omit [Host] in
theorem ofInt_probe {j : Nat} (hj : j ≤ 8) :
    BitVec.ofInt 64 (33864 - 4096 * (j : Int)) = BitVec.ofNat 64 (33864 - 4096 * j) := by
  rw [show (33864 - 4096 * (j : Int)) = ((33864 - 4096 * j : Nat) : Int) by omega]
  exact BitVec.ofInt_natCast 64 _

/-- **The stack probe** (`b1`), from page `j`: RSP `4096 j` below the probe's start, R11 its end,
in the frame's `33896` bytes from `G` (`frm m - 8`); to `b2` with RSP `1096` above `G`, the other
registers kept, memory changed only in the frame. -/
theorem probe_loop (hp : Placed code k) {G : BitVec 64} (hG : G.toNat + 33896 ≤ 2 ^ 64) (hCG : ∀ p, InRange G 33896 p → C.Rd p ∧ C.Wr p) :
    ∀ n j, j + n + 1 = 8 → ∀ st : MachineState, st.pc = Host.addrOf (k + b1Offset) →
      reg st.data .rsp = G + BitVec.ofNat 64 (33864 - 4096 * j) →
      reg st.data .r11 = G + BitVec.ofNat 64 1096 → Mapped st.data.dmem G 33896 →
      Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + b2Offset) ∧
        reg st'.data .rsp = G + BitVec.ofNat 64 1096 ∧
        (∀ r, r ≠ .rsp → reg st'.data r = reg st.data r) ∧ Kept st.data.dmem st'.data.dmem ∧
        SameOutside st.data.dmem st'.data.dmem (InRange G 33896) ∧ st'.data.df = st.data.df) st := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro j hj st hpc hrsp hr11 hmap
    have hj8 : j < 8 := by omega
    let env : Env := Env.ofMachine st.data [(G, 33896)]
    have hwf : env.WF :=
      Env.wf_of ⟨⟨hmap, show NoWrap G 33896 by unfold NoWrap; omega⟩, trivial⟩
        (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    obtain ⟨S', x, hx, hex, hmem, hrsp', hregs⟩ := probe_run j hj8
    obtain ⟨hl1, hl2, hl3⟩ := lS_reg j
    have hm : Match env (lS j) st.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
      · show reg st.data .rsp = G + BitVec.ofInt 64 (33864 - 4096 * (j : Int))
        rw [ofInt_probe (by omega), hrsp]
      · show reg st.data .r11 = G + BitVec.ofInt 64 1096
        rw [show BitVec.ofInt 64 1096 = BitVec.ofNat 64 1096 from BitVec.ofInt_natCast 64 1096, hr11]
    refine exec_atCF (b1_at hp) hx hwf (fun _ h ↦ by rw [hex] at h; cases h)
      (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCG p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCG p h).2) (Nat.le_refl _) (by decide))⟩, trivial⟩) hpc hm
      fun st1 hm1 hpc1 ↦ ?_
    have hreg1 : ∀ r, r ≠ .rsp → reg st1.data r = reg st.data r := by
      intro r hr
      by_cases h11 : r = .r11
      · subst h11
        rw [NativeRustcX64.reg, hm1.regs .r11 _ ((hregs .r11 (mem_allRegs _) hr).trans hl2)]
        show G + BitVec.ofInt 64 1096 = _
        rw [show BitVec.ofInt 64 1096 = BitVec.ofNat 64 1096 from BitVec.ofInt_natCast 64 1096, hr11]
      · rw [NativeRustcX64.reg, hm1.regs r _ ((hregs r (mem_allRegs r) hr).trans
          (hl3 r (mem_allRegs r) hr h11))]
        rfl
    have hrsp1 : reg st1.data .rsp = G + BitVec.ofNat 64 (33864 - 4096 * (j + 1)) := by
      rw [NativeRustcX64.reg, hm1.regs .rsp _ hrsp']
      show G + BitVec.ofInt 64 ((33864 : Int) - 4096 * ((j + 1 : Nat) : Int)) = _
      rw [ofInt_probe (by omega)]
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange G 33896) := by
      intro p hp
      refine hm1.get?_mem0 hwf fun hW ↦ hp ?_
      obtain ⟨w, -, b, sz, hb, hin⟩ := written_in (fun w hw b sz hb ↦ by
        rw [hmem] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        simp only [env, Env.ofMachine_regions] at hb
        have hrg : 0 < [(G, 33896)].length := (List.getElem?_eq_some_iff.mp hb).1
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, rfl⟩ := hb
        show 33864 - 4096 * (j + 1) + 8 ≤ 33896
        omega) hW
      generalize w.r = rg at hb
      have hrg : rg < 1 := (List.getElem?_eq_some_iff.mp hb).1
      rcases (show rg = 0 by omega) with rfl
      simp only [env, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact hin
    rw [hex] at hpc1
    simp only [PcOk, SBool.eval] at hpc1
  · -- The last page: on to `b2`.
    have h7 : decide (j < 7) = false := by simp; omega
    rw [h7] at hpc1
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc1
    refine .done _ ⟨hpc1.trans (by rw [Nat.add_assoc, b1_next]), ?_, hreg1, hk1, hs1, hm1.df⟩
    rw [hrsp1, show j = 7 by omega]
  · -- Another page.
    have h7 : decide (j < 7) = true := by simp; omega
    rw [h7] at hpc1
    simp only [↓reduceIte] at hpc1
    refine (ih (j + 1) (by omega) st1 (hpc1.trans (label_1_eq hp)) hrsp1
      ((hreg1 .r11 (by decide)).trans hr11) (mapped_congr' hk1 hmap)).monoR
      fun st2 ⟨hpc2, hrsp2, hreg2, hk2, hs2, hdf2⟩ ↦
        ⟨hpc2, hrsp2, fun r hr ↦ (hreg2 r hr).trans (hreg1 r hr), fun a ha ↦ hk2 a (hk1 a ha),
          fun a ha ↦ (hs2 a ha).trans (hs1 a ha), hdf2.trans hm1.df⟩

end

@[expose] public section

/-- **Closure1 at its call of `__tls_get_addr`**, entered at `m`: RSP the return address below the frame, RDI `WORKER_ID`'s `tls_index`, RBX the view, R15 the
closure, R14 the claim's start, RBP the pushed RBP's address, R12 and R13 kept; the pushes and the claim's end in place. -/
structure AtTls [Host] (k : Nat) (E : SkipEnv) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + b3Offset)
  rsp : rspOf st.data = frm m - 8#64
  rdi : reg st.data .rdi = E.tlsIndex
  df : st.data.df = false
  rbx : reg st.data .rbx = E.view
  r15 : reg st.data .r15 = E.env
  r14 : reg st.data .r14 = reg m .rsi
  rbp : reg st.data .rbp = rspOf m - 8#64
  r12 : reg st.data .r12 = reg m .r12
  r13 : reg st.data .r13 = reg m .r13
  saves : Saves m st.data.dmem
  stop : WordAt st.data.dmem (frm m + 248#64) 8 (reg m .rdx).toNat
  kept : Kept m.dmem st.data.dmem
  same : SameOutside m.dmem st.data.dmem (InRange (frm m - 8#64) ((rspOf m).toNat - (frm m - 8#64).toNat))

/-- **Closure1 at `b3`**, entered at `m`, after `__tls_get_addr` returned `tb`. -/
structure AtSlot [Host] (k : Nat) (E : SkipEnv) (m : MachineData) (tb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b3Offset)
  rsp : rspOf st.data = frm m
  rbx : reg st.data .rbx = E.view
  r15 : reg st.data .r15 = E.env
  r14 : reg st.data .r14 = reg m .rsi
  rax : reg st.data .rax = tb
  rbp : reg st.data .rbp = rspOf m - 8#64
  r12 : reg st.data .r12 = reg m .r12
  r13 : reg st.data .r13 = reg m .r13
  saves : Saves m st.data.dmem
  stop : WordAt st.data.dmem (frm m + 248#64) 8 (reg m .rdx).toNat
  df : st.data.df = false

end

public section
variable [Host] {C : Conf} {k : Nat}

/-- **Closure1's entry, to its call of `__tls_get_addr`**: the prologue, the probe, and the claim's end at `frm m + 248`. -/
theorem entry_call (hp : Placed code k) {S : Nat} (hS : closure1Frame ≤ S) {E : SkipEnv} {m : MachineData}
    (hst : StackOk m S) (hal : (rspOf m).toNat % 16 = 8) (hrdi : reg m .rdi = E.env)
    (hview : WordAt m.dmem E.env 8 E.view.toNat) (henvM : Mapped m.dmem E.env 16) (henvN : NoWrap E.env 16)
    (htlsL : E.tlsIndex = (Kraken.label! tlsldL).toBitVec) (hJ : ∀ p, scratchRet m S p → ¬ InRange E.env 16 p) (hdf : m.df = false)
    (hCs : ∀ p, scratchRet m S p → C.Rd p ∧ C.Wr p) (hCe : ∀ p, InRange E.env 16 p → C.Rd p) :
    Eventually C.tr (AtTls k E m) ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hS' := hS
  rw [show closure1Frame = 33968 from rfl] at hS'
  have hS0 := hst.1
  have htop := hst.2.1
  obtain ⟨hF32, hF1, hF2⟩ := frm_toNat (m := m) (by omega) hal
  set F := frm m with hFdef
  set G := F - 8#64 with hGdef
  have hG : G.toNat = F.toNat - 8 := by rw [hGdef]; bv_omega
  have hz : ∀ n : Nat, BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := fun n ↦ BitVec.ofInt_natCast 64 n
  -- The frame and the pushes are the entry's stack.
  have hscr : ∀ p, InRange G ((rspOf m).toNat - G.toNat) p → scratchRet m S p := fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    rw [scratchRet_iff (by omega) htop]
    omega
  have hGm : Mapped m.dmem G 33896 := stk_mapped hst (by omega) (by omega)
  have hCF : ∀ p, InRange G 33896 p → C.Rd p ∧ C.Wr p := fun p h ↦ hCs p (hscr p (by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h ⊢
    omega))
  refine (b0_run hp hst hS hal hCs).bindR
    fun st1 ⟨hpc1, hrsp1, hr111, hrbp1, hreg1, hsv1, hk1, hs1, hdf1⟩ ↦ ?_
  refine (probe_loop hp (G := G) (by omega) hCF 7 0 rfl st1 hpc1 (by simpa using hrsp1) hr111
    (mapped_congr' hk1 hGm)).bindR fun st2 ⟨hpc2, hrsp2, hreg2, hk2, hs2, hdf2⟩ ↦ ?_
  have hreg12 : ∀ r, r ≠ .rsp → r ≠ .r11 → r ≠ .rbp → reg st2.data r = reg m r := fun r h1 h2 h3 ↦
    (hreg2 r h1).trans (hreg1 r h1 h2 h3)
  have hk12 : Kept m.dmem st2.data.dmem := fun a ha ↦ hk2 a (hk1 a ha)
  -- `b2`: the frame, the closure's words.
  let ret2 := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  let env2 : Env := { Env.ofMachine st2.data [(G, 33896), (E.env, 16)] (fun _ ↦ 0) ret2 with
    roRegions := [1] }
  have hapE : Apart G 33896 E.env 16 :=
    apart_of_not_inRange (by omega) (by decide) (by decide) fun i hi h ↦
      (hJ _ (hscr _ (by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h ⊢
        omega))) (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨mapped_congr' hk12 hGm, show NoWrap G 33896 by unfold NoWrap; omega⟩,
      ⟨mapped_congr' hk12 henvM, henvN⟩, trivial⟩ ?_
    intro r r' b b' n n' hro hne h1 h2
    have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by simp only [env2, List.mem_singleton] at hro; omega
    subst hr0
    have hr1 : r' = 1 := by omega
    subst hr1
    simp only [env2, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hapE
  have hm2 : Match env2 b2S st2.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st2.data .rsp = G + BitVec.ofInt 64 1096
      rw [show BitVec.ofInt 64 1096 = BitVec.ofNat 64 1096 from hz 1096, hrsp2]
    · show reg st2.data .rdi = E.env + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero, hreg12 .rdi (by decide) (by decide) (by decide), hrdi]
  obtain ⟨hx2, hmem2, hrsp2', hrbx2, hrdi2, hr142, hr152, hkeep2⟩ := q2_out
  refine exec_atC (b2_at hp) q2.run hwf2 (fun _ _ ↦ rfl)
    (envIn_regs ⟨⟨wr_all (fun p h ↦ (hCF p h).1) (Nat.le_refl _) (by decide), .inr (wr_all (fun p h ↦ (hCF p h).2) (Nat.le_refl _) (by decide))⟩,
      ⟨wr_all hCe (Nat.le_refl _) (by decide), .inl (by simp [env2])⟩, trivial⟩) hpc2 hm2 fun st3 hm3 hpc3 ↦ ?_
  rw [hx2] at hpc3
  have hrsp3 : rspOf st3.data = G := by
    show reg st3.data .rsp = G
    rw [NativeRustcX64.reg, hm3.regs .rsp _ hrsp2']
    show G + BitVec.ofInt 64 0 = G
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (InRange G 33896) := by
    intro p hp
    refine hm3.get?_mem0_ro hwf2 fun hW ↦ hp ?_
    obtain ⟨w, hw, b, sz, hb, hin⟩ := written_in (fun w hw b sz hb ↦ by
      rw [hmem2] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        simp only [env2, Env.ofMachine_regions, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨-, rfl⟩ := hb <;> decide) hW
    rw [hmem2] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
      simp only [env2, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> exact hin
  -- Memory at the call: changed only in the frame and the pushes.
  have hW1 : ∀ p, InRange G 33896 p → InRange G ((rspOf m).toNat - G.toNat) p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h ⊢
    omega
  have hk13 : Kept m.dmem st3.data.dmem := fun a ha ↦ hk3 a (hk12 a ha)
  have hs13 : SameOutside m.dmem st3.data.dmem (InRange G ((rspOf m).toNat - G.toNat)) := by
    intro p hp
    rw [hs3 p fun h ↦ hp (hW1 p h), hs2 p fun h ↦ hp (hW1 p h)]
    refine hs1 p fun h ↦ hp ?_
    rwa [← hGdef, show (rspOf m).toNat - F.toNat + 8 = (rspOf m).toNat - G.toNat by omega] at h
  have hreg3 : ∀ r v, q2.out.reg r = some v → reg st3.data r = v.eval env2 := fun r v h ↦
    hm3.regs r v h
  have hrdi3 : reg st3.data .rdi = E.tlsIndex := by
    rw [hreg3 _ _ hrdi2, htlsL]
    rfl
  have hdf3 : st3.data.df = false := hm3.df.trans (hdf2.trans (hdf1.trans hdf))
  have hpush : ∀ p, InRange (rspOf m - 48#64) 48 p → scratchRet m S p ∧ G.toNat ≤ p.toNat ∧
      ¬ InRange G 33896 p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by bv_omega)] at h
    rw [scratchRet_iff (by omega) htop, ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
    omega
  have hmapS : ∀ p, scratchRet m S p → p.toNat < (rspOf m).toNat → (m.dmem.get? p).isSome := by
    intro p hp hlt
    rw [scratchRet_iff (by omega) htop] at hp
    have := stk_mapped hst (a := p) (n := 1) (by omega) (by omega) 0 (by omega)
    rwa [BitVec.add_zero] at this
  have hb256 := hm3.bytesAt_write (r := 0) (o := 256) (n := 8) (v := .reg .rdx) rfl (by omega)
    (by rw [hmem2]; decide)
  have hw256 := ProverX64V3Clmul.Pool.GPowers.wordAt_of_bytesAt hb256
  rw [show (Sym.reg .rdx).eval env2 = reg m .rdx from
    hreg12 .rdx (by decide) (by decide) (by decide)] at hw256
  have hG256 : G + BitVec.ofNat 64 256 = F + 248#64 := by rw [hGdef]; bv_omega
  refine .done _ ⟨hpc3.1, by rw [hpc3.2, Nat.add_assoc, b2_next], hrsp3, hrdi3, hdf3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← hG256]; exact hw256, hk13, hs13⟩
  · rw [hreg3 _ _ hrbx2]
    show env2.load 1 0 8 = E.view
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf st2.data.dmem (E.env + BitVec.ofNat 64 0) 8) = E.view
    rw [BitVec.add_zero, (hview.of_agree fun i hi ↦ ?_).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine (hs2 _ fun h ↦ ?_).trans (hs1 _ fun h' ↦ ?_)
    · exact hJ _ (hscr _ (hW1 _ h))
        (ProverX64V3Clmul.Runtime.inRange_add (n := 16) (i := i) (by decide) (by omega))
    · refine hJ _ (hscr _ ?_)
        (ProverX64V3Clmul.Runtime.inRange_add (n := 16) (i := i) (by decide) (by omega))
      rwa [← hGdef, show (rspOf m).toNat - F.toNat + 8 = (rspOf m).toNat - G.toNat by omega] at h'
  · rw [hreg3 _ _ hr152]
    show E.env + BitVec.ofInt 64 0 = E.env
    rw [show BitVec.ofInt 64 0 = 0#64 from hz 0, BitVec.add_zero]
  · rw [hreg3 _ _ hr142]
    exact hreg12 .rsi (by decide) (by decide) (by decide)
  · rw [hreg3 _ _ ((hkeep2 .rbp (mem_allRegs _) (by decide) (by decide) (by decide) (by decide) (by decide)))]
    exact (hreg2 .rbp (by decide)).trans hrbp1
  · rw [hreg3 _ _ ((hkeep2 .r12 (mem_allRegs _) (by decide) (by decide) (by decide) (by decide) (by decide)))]
    exact hreg12 .r12 (by decide) (by decide) (by decide)
  · rw [hreg3 _ _ ((hkeep2 .r13 (mem_allRegs _) (by decide) (by decide) (by decide) (by decide) (by decide)))]
    exact hreg12 .r13 (by decide) (by decide) (by decide)
  · exact (hsv1.of_same (by omega) fun p hp ↦ hs2 p (hpush p hp).2.2).of_same (by omega)
      fun p hp ↦ hs3 p (hpush p hp).2.2

/-- **The return of `__tls_get_addr`**: it kept the callee-saved registers, and the entry's stack from the frame's base up. -/
theorem AtTls.back {S : Nat} {E : SkipEnv} {m : MachineData} {tb : BitVec 64} {st3 st4 : MachineState} (h : AtTls k E m st3) (hst : StackOk m S)
    (hS : closure1Frame ≤ S) (hal : (rspOf m).toNat % 16 = 8) (hpc : st4.pc = retOf st3.data) (hrsp4 : rspOf st4.data = rspOf st3.data + 8#64)
    (hsv4 : ∀ r, calleeSaved r = true → st4.data.regs.get64 r = st3.data.regs.get64 r) (hdf4 : st4.data.df = false) (hrax : reg st4.data .rax = tb)
    (hkeep4 : ∀ p, scratchRet m S p → (frm m - 8#64).toNat ≤ p.toNat → (st3.data.dmem.get? p).isSome → st4.data.dmem.get? p = st3.data.dmem.get? p) :
    AtSlot k E m tb st4 := by
  have hS' := hS
  rw [show closure1Frame = 33968 from rfl] at hS'
  have hS0 := hst.1
  have htop := hst.2.1
  obtain ⟨hF32, hF1, hF2⟩ := frm_toNat (m := m) (by omega) hal
  set F := frm m with hFdef
  set G := F - 8#64 with hGdef
  have hG : G.toNat = F.toNat - 8 := by rw [hGdef]; bv_omega
  have hscr : ∀ p, InRange G ((rspOf m).toNat - G.toNat) p → scratchRet m S p := fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    rw [scratchRet_iff (by omega) htop]
    omega
  have hk13 := h.kept
  have hpush : ∀ p, InRange (rspOf m - 48#64) 48 p → scratchRet m S p ∧ G.toNat ≤ p.toNat ∧
      ¬ InRange G 33896 p := fun p h ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by bv_omega)] at h
    rw [scratchRet_iff (by omega) htop, ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
    omega
  have hmapS : ∀ p, scratchRet m S p → p.toNat < (rspOf m).toNat → (m.dmem.get? p).isSome := by
    intro p hp hlt
    rw [scratchRet_iff (by omega) htop] at hp
    have := stk_mapped hst (a := p) (n := 1) (by omega) (by omega) 0 (by omega)
    rwa [BitVec.add_zero] at this
  have hG256 : G + BitVec.ofNat 64 256 = F + 248#64 := by rw [hGdef]; bv_omega
  have hw256 : WordAt st3.data.dmem (G + BitVec.ofNat 64 256) 8 (reg m .rdx).toNat := by rw [hG256]; exact h.stop
  refine ⟨hpc.trans h.ret, ?_, (hsv4 .rbx rfl).trans h.rbx, (hsv4 .r15 rfl).trans h.r15, (hsv4 .r14 rfl).trans h.r14, hrax, (hsv4 .rbp rfl).trans h.rbp,
    (hsv4 .r12 rfl).trans h.r12, (hsv4 .r13 rfl).trans h.r13, ?_, ?_, hdf4⟩
  · rw [hrsp4, h.rsp, ← hFdef]
    exact BitVec.sub_add_cancel _ _
  · refine h.saves.of_same (by omega) fun p hp ↦ ?_
    obtain ⟨h1, h2, -⟩ := hpush p hp
    refine hkeep4 p h1 h2 (hk13 _ (hmapS p h1 ?_))
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by bv_omega)] at hp
    have : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := by bv_omega
    omega
  · rw [← hG256]
    refine hw256.of_agree fun i hi ↦ ?_
    have hn : (G + BitVec.ofNat 64 256 + BitVec.ofNat 64 i).toNat = G.toNat + 256 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)]
    have hin : InRange G ((rspOf m).toNat - G.toNat) (G + BitVec.ofNat 64 256 + BitVec.ofNat 64 i) := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hn]
      omega
    exact hkeep4 _ (hscr _ hin) (by omega) (hk13 _ (hmapS _ (hscr _ hin) (by omega)))

/-- **Closure1's entry, to `b3`**: the prologue, the probe, the claim's end at `frm m + 248`, and
`__tls_get_addr` on `WORKER_ID`'s `tls_index`, which returns `tb`. RSP the frame's base, RBX the
view, R15 the closure, R14 the claim's start, RBP the pushed RBP's address, R12 and R13 kept; the
pushes in place; the runtime's effect a `Frame` from the entry on its stack, the live blocks
unchanged. -/
theorem entry_run (hp : Placed code k) {rt : Runtime} {S S' : Nat} {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt S' tb)
    (hplt : PltJmp "__tls_get_addr")
    (hS : closure1Frame + S' ≤ S) {E : SkipEnv} {σ : RtState} {m : MachineData}
    (hst : StackOk m S) (hal : (rspOf m).toNat % 16 = 8) (hrdi : reg m .rdi = E.env)
    (hview : WordAt m.dmem E.env 8 E.view.toNat) (henvM : Mapped m.dmem E.env 16)
    (henvN : NoWrap E.env 16) (htlsM : Mapped m.dmem E.tlsIndex 16) (htlsN : NoWrap E.tlsIndex 16)
    (htls8 : WordAt m.dmem (E.tlsIndex + 8#64) 8 0)
    (htlsL : E.tlsIndex = (Kraken.label! tlsldL).toBitVec)
    (hJ : ∀ p, scratchRet m S p → ¬ InRange E.env 16 p ∧ ¬ InRange E.tlsIndex 16 p)
    (hoff : ∀ p, scratchRet m S p → ¬ σ.own p ∧ GotApart p 1)
    (hrt : RtAt rt σ m.dmem) (hdf : m.df = false) :
    Eventually (step1 Host.exe) (fun st ↦ AtSlot k E m tb st ∧
      ∃ σ', Frame rt σ σ' (scratch m S) (fun _ ↦ False) m st.data ∧ σ'.live = σ.live)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hS' := hS
  rw [show closure1Frame = 33968 from rfl] at hS'
  have hS0 := hst.1
  have htop := hst.2.1
  obtain ⟨hF32, hF1, hF2⟩ := frm_toNat (m := m) (by omega) hal
  refine (entry_call (C := .all) hp (Nat.le_trans (Nat.le_add_right _ _) hS) hst hal hrdi hview henvM henvN htlsL (fun p hp ↦ (hJ p hp).1) hdf
    (fun _ _ ↦ ⟨trivial, trivial⟩) fun _ _ ↦ trivial).bind fun st3 h3 ↦ ?_
  set F := frm m with hFdef
  set G := F - 8#64 with hGdef
  have hG : G.toNat = F.toNat - 8 := by rw [hGdef]; bv_omega
  have hscr : ∀ p, InRange G ((rspOf m).toNat - G.toNat) p → scratchRet m S p := fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp
    rw [scratchRet_iff (by omega) htop]
    omega
  have hpre : RtPre rt S σ m := ⟨hst, hrt.1, hrt.2.1, fun p hp ↦ (hoff p hp).1, hrt.2.2,
    fun l hl i hi hp ↦ (hoff _ hp).2 l hl i hi (by simp [InRange])⟩
  have hk13 := h3.kept
  have hs13 : SameOutside m.dmem st3.data.dmem (InRange G ((rspOf m).toNat - G.toNat)) := h3.same
  have hrsp3 : rspOf st3.data = G := h3.rsp
  have hrdi3 := h3.rdi
  -- `__tls_get_addr`: its stack below the frame, inside the entry's.
  have hj : (rspOf m).toNat - G.toNat ≤ 33968 := by omega
  have hpre3 : RtPre rt S' σ st3.data := by
    have hG' : rspOf m - BitVec.ofNat 64 ((rspOf m).toNat - G.toNat) = G := by bv_omega
    refine RtPre.of_push (j := (rspOf m).toNat - G.toNat) ?_ ?_ hk13 (by rw [hG']; exact hs13)
    · refine ⟨StackOk.mono hst (by omega), hrt.1, hrt.2.1, fun p hp ↦ (hoff p ?_).1, hrt.2.2,
        fun l hl i hi hp ↦ (hoff (gotAddr l + BitVec.ofNat 64 i) ?_).2 l hl i hi (by simp [InRange])⟩
      · rw [scratchRet_iff (by omega) htop] at hp ⊢; omega
      · rw [scratchRet_iff (by omega) htop] at hp ⊢; omega
    · rw [hrsp3]
      bv_omega
  have hspec := ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ
  have hdf3 := h3.df
  have h4 := hspec st3.data ⟨hpre3, by rw [hrdi3]; exact mapped_congr' hk13 htlsM,
    by rw [hrdi3]; exact htlsN, .of (by rw [hrsp3]; omega) hdf3⟩
  rw [← h3.pc] at h4
  refine h4.bind fun st4 ⟨hpc4, hrsp4, ⟨⟨σ', hpost, hkl, hrax, hhole⟩, hdf4⟩⟩ ↦ ?_
  have hsv4 := hpost.1.1
  -- The call keeps the bytes of the entry's stack from the frame's base up.
  have hkeep4 : ∀ p, scratchRet m S p → G.toNat ≤ p.toNat → (st3.data.dmem.get? p).isSome →
      st4.data.dmem.get? p = st3.data.dmem.get? p := fun p hp hGp hs ↦
    hpost.2.2.2.1 p fun h ↦ by
      rcases h with h | h | h | h
      · exact (hoff p hp).1 h
      · rw [scratch_iff (by rw [hrsp3]; omega), hrsp3] at h
        omega
      · exact h
      · exact not_isNone_of_isSome hs h
  refine .done _ ⟨h3.back hst (Nat.le_trans (Nat.le_add_right _ _) hS) hal hpc4 hrsp4 hsv4 hdf4 ?_ hkeep4, σ', ?_, hkl⟩
  · rw [hrax, hrdi3, ((htls8.of_agree fun i hi ↦ hs13 _ fun h ↦ (hJ _ (hscr _ h)).2 ?_)).2]
    · exact BitVec.add_zero _
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)
  · have hf1 := Frame.of_writes hpre hk13 hs13 hscr
    refine (hf1.trans (Frame.of_post hpost hhole)).mono (fun p hp ↦ ?_)
      fun p hp ↦ by rcases hp with h | h <;> exact h
    rw [scratch_iff (by omega)]
    rcases hp with h | h
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
      omega
    · rw [scratch_iff (by rw [hrsp3]; omega), hrsp3] at h
      omega

end

end ProverX64V3Clmul.KeccakGkr.Skip
