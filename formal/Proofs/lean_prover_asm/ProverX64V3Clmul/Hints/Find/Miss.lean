module

public import ProverX64V3Clmul.Hints.Find.Ends
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `GPow::find` when the coarse index misses: the blocks about the call of `bounded_dlog`

- `block5`: `log2_ceil_usize(bound)` and the call `bounded_dlog(out, x, nbits)`, `out` the 32 bytes at `E - 72`;
- `block6`: its tag and the low word of its value, to `b17`;
- `optU32_ret`: the result in EAX:EDX at the return, from `b17`'s state (`AtRet`).
-/

namespace ProverX64V3Clmul.Hints.FindProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Execute.GPowFind
open ProverX64V3Clmul.Runtime ProverAsm.Model.Hints LeanVM.Parameters ProverX64V3Clmul.Hints
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- **At `b17`**, about to return `r` (in RDX, its flag in AL), the frame of the entry `m0` in
place. -/
structure AtRet [Host] (k : Nat) (m0 : MachineData) (bound s : BitVec 64) (r : Option Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b17Offset)
  rsp : rspOf st.data = rspOf m0 - 72#64
  rbx : reg st.data .rbx = bound
  r13 : reg st.data .r13 = s
  map : Mapped st.data.dmem (rspOf m0 - 80#64) 88
  pushed : Pushed m0 st.data.dmem
  df : st.data.df = false
  rdx : ∀ v, r = some v → reg st.data .rdx = BitVec.ofNat 64 v
  al : (reg st.data .rax).getLsbD 0 = r.isSome

end

public section

/-! ## The model's exponents fit a word -/

/-- `resolveLoop`'s exponent: one `find` gives, plus the divisions before it. -/
theorem resolveLoop_some {find : K → Option Nat} :
    ∀ {n j : Nat} {y : K} {r : Nat}, resolveLoop find n j y = some r →
      ∃ y' k j', find y' = some k ∧ r = k + j' ∧ j' < j + n
  | 0, _, _, _, h => by simp [resolveLoop] at h
  | n + 1, j, y, r, h => by
    simp only [resolveLoop] at h
    split at h
    · rename_i k hk
      exact ⟨y, k, j, hk, (Option.some.inj h).symm, by omega⟩
    · obtain ⟨y', k, j', h1, h2, h3⟩ := resolveLoop_some h
      exact ⟨y', k, j', h1, h2, by omega⟩

/-- The coarse index's exponent of `x`, within `64` divisions: below `2 ^ 64`. -/
theorem resolve_lt {t : GPow} (hinv : t.Inv) {x : K} {r : Nat} (h : t.resolve x = some r) :
    r < 2 ^ 64 := by
  obtain ⟨y, k, j, hk, rfl, hj⟩ := resolveLoop_some h
  have hm := ((Index.find_eq_some_iff hinv.coarse_wf).mp hk)
  have := (hinv.coarse y k hm).2
  have := hinv.strides_le
  simp only [stride] at hj
  omega

/-! ## `bounded_dlog`'s result -/

/-- The tag byte of an `Option<u128>`, from its tag word. -/
theorem load_tag [Kraken.Labels] {env : Env} {r o : Nat} {b : Bool}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 (if b then 1 else 0)) :
    (UnOp.apply (.zext .W8) .W32 (env.load r o 1)).getLsbD 0 = b := by
  have hl : env.load r o 1 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 o) 8 % 256) := by
    rw [load_eq_wordOf]
    congr 1
    have := ProverX64V3Clmul.Pool.GPowers.wordOf_add env.mem0 (env.base r + BitVec.ofNat 64 o) 1 7
    have h1 := ProverX64V3Clmul.Pool.GPowers.wordOf_lt env.mem0 (env.base r + BitVec.ofNat 64 o) 1
    rw [show (1 : Nat) + 7 = 8 from rfl] at this
    omega
  rw [hl, h.2]
  cases b <;> rfl

/-- The low word of an `Option<u128>`'s value. -/
theorem load_lo [Kraken.Labels] {env : Env} {r o : Nat} {w : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 16 w) :
    env.load r o 8 = BitVec.ofNat 64 (w % 2 ^ 64) := by
  rw [load_eq_wordOf, (ProverX64V3Clmul.Pool.GPowers.wordAt16 h).1]

variable [Host] {C : RunCfg} {k : Nat} {c : Co} {E bound x s : BitVec 64} {d1 : DataMem}

/-- **`b5`**: `log2_ceil_usize(bound)` and the call of `bounded_dlog`. -/
theorem block5 (hp : Placed code k) (hC : C.Ok) (hfr : Mapped d1 (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88)
    (hfE : ∀ i < 88, C.Mine (E - 80#64 + BitVec.ofNat 64 i)) {st : MachineState} {R : MachineState → Prop}
    (hst : In k c E bound x s d1 b5Offset st)
    (cont : ∀ st5 : MachineState, st5.pc = Kraken.label! dlogLabel → retOf st5.data = Host.addrOf (k + b6Offset) →
      rspOf st5.data = E - 80#64 → reg st5.data .rdi = E - 80#64 + 8#64 → reg st5.data .rsi = x →
      ((reg st5.data .rdx).setWidth 32).toNat = log2CeilUsize bound.toNat → reg st5.data .rbx = bound → reg st5.data .r13 = s →
      Kept st.data.dmem st5.data.dmem → SameOutside st.data.dmem st5.data.dmem (InRange (E - 80#64) 8) →
      st5.data.df = st.data.df → Eventually C.tr R st5) : Eventually C.tr R st := by
  have hwf5 : (stkEnv E st.data (Host.addrOf (k + b5Offset + b5.length)).toBitVec).WF := stk_wf (hst.mem ▸ hfr)
  refine run_blk hC (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) p5.run hwf5 (.cons (.of_mine hfE) .nil) (fun _ _ ↦ rfl)
    hst.pc (stk_match hst.regs.rsp) fun st5 hm5' hpc5 hdf5 ↦ ?_
  rw [p5_exit] at hpc5
  obtain ⟨hpc5, hret5'⟩ := hpc5
  obtain ⟨hrdx5, hrdi5, hrsi5, hrsp5, hrbx5, hr135⟩ := p5_regs
  have r5 : ∀ r v, p5.out.reg r = some v → reg st5.data r = v.eval (stkEnv E st.data (Host.addrOf (k + b5Offset + b5.length)).toBitVec) :=
    fun r v hv ↦ hm5'.regs r v hv
  refine cont st5 hpc5 (by rw [hret5', Nat.add_assoc, b5_next]) ?_ ?_ ((r5 _ _ hrsi5).trans hst.regs.rsi) ?_
    ((r5 _ _ hrbx5).trans hst.regs.rbx) ((r5 _ _ hr135).trans hst.regs.r13) (hm5'.kept hwf5) (fun q hq ↦ ?_) hdf5
  · rw [show rspOf st5.data = reg st5.data .rsp from rfl, r5 _ _ hrsp5]
    show E - 80#64 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · rw [r5 _ _ hrdi5]
    show E - 80#64 + BitVec.ofInt 64 8 = _
    rw [show BitVec.ofInt 64 8 = 8#64 by decide]
  · rw [r5 _ _ hrdx5, nbitsS_eval]
    show log2CeilUsize (reg st.data .rbx).toNat = _
    rw [hst.regs.rbx]
  · refine hm5'.get?_mem0 hwf5 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    have hnw := hfr.2
    unfold NoWrap at hnw
    rw [p5_mem, List.mem_singleton] at hw'
    subst hw'
    cases hbs
    rw [inRange_num rfl (by omega)]
    simp only at h1 h2
    omega

/-- **`b6`**: the tag of `bounded_dlog`'s result `r` in AL, the low word of its value in RDX; on to `b17`. -/
theorem block6 (hp : Placed code k) (hC : C.Ok) (hfE : ∀ i < 88, C.Mine (E - 80#64 + BitVec.ofNat 64 i)) {st : MachineState}
    {R : MachineState → Prop} {r : Option Nat} (hfr : Mapped st.data.dmem (E - 80#64) 88 ∧ NoWrap (E - 80#64) 88)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) (hrsp : rspOf st.data = E - 72#64)
    (htag : WordAt st.data.dmem (E - 80#64 + 8#64) 8 (if r.isSome then 1 else 0))
    (hval : ∀ v, r = some v → WordAt st.data.dmem (E - 80#64 + 8#64 + 16#64) 16 v)
    (cont : ∀ st7 : MachineState, st7.pc = Host.addrOf (k + b17Offset) → rspOf st7.data = E - 72#64 →
      reg st7.data .rbx = reg st.data .rbx → reg st7.data .r13 = reg st.data .r13 → st7.data.dmem = st.data.dmem →
      st7.data.df = st.data.df → (∀ v, r.map (· % 2 ^ 64) = some v → reg st7.data .rdx = BitVec.ofNat 64 v) →
      (reg st7.data .rax).getLsbD 0 = (r.map (· % 2 ^ 64)).isSome → Eventually C.tr R st7) : Eventually C.tr R st := by
  have hwf6 : (stkEnv E st.data 0).WF := stk_wf hfr
  refine run_blk hC (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) p6.run hwf6 (.cons (.of_mine hfE) .nil)
    (fun _ h ↦ by rw [p6_exit] at h; cases h) hpc (stk_match hrsp) fun st7 hm7 hpc7 hdf7 ↦ ?_
  rw [p6_exit] at hpc7
  simp only [PcOk] at hpc7
  obtain ⟨hrax7, hrdx7, hrbx7, hrsp7, hr137⟩ := p6_regs
  have hbase : (stkEnv E st.data 0).base 0 + BitVec.ofNat 64 8 = E - 80#64 + 8#64 := rfl
  have hbase24 : (stkEnv E st.data 0).base 0 + BitVec.ofNat 64 24 = E - 80#64 + 8#64 + 16#64 := by
    show E - 80#64 + BitVec.ofNat 64 24 = E - 80#64 + 8#64 + 16#64
    rw [BitVec.add_assoc]; rfl
  refine cont st7 (by rw [hpc7, hp.label label_16_at, label_16_eq]) ?_ (hm7.regs _ _ hrbx7) (hm7.regs _ _ hr137)
    (hm7.dmem_eq hwf6 p6_mem) hdf7 (fun v hv ↦ ?_) ?_
  · show st7.data.regs.get64 .rsp = _
    rw [hm7.regs _ _ hrsp7]; exact ptr8 E
  · show st7.data.regs.get64 .rdx = _
    rw [hm7.regs _ _ hrdx7]
    show (stkEnv E st.data 0).load 0 24 8 = _
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact load_lo (by rw [hbase24]; exact hval w hw)
  · show (st7.data.regs.get64 .rax).getLsbD 0 = _
    rw [hm7.regs _ _ hrax7, Option.isSome_map]
    exact load_tag (by rw [hbase]; exact htag)

omit [Host] in
/-- **`findBelow` in EAX:EDX** at the return, from the exponent `r` in RDX and AL at `b17`. -/
theorem optU32_ret {m m' : MachineData} {b : BitVec 64} {r : Option Nat} (hrbx : reg m .rbx = b)
    (hrdx0 : ∀ v, r = some v → reg m .rdx = BitVec.ofNat 64 v) (hal : (reg m .rax).getLsbD 0 = r.isSome)
    (hlt : ∀ v, r = some v → v < 2 ^ 64)
    (hrax : (reg m' .rax).setWidth 32 =
      (if (reg m .rdx).ult (reg m .rbx) && (reg m .rax).getLsbD 0 then 1#32 else 0#32))
    (hrdx : reg m' .rdx = reg m .rdx) : OptU32 m' (r.filter (· < b.toNat)) := by
  cases r with
  | none =>
    refine ⟨?_, fun _ h ↦ by simp at h⟩
    rw [hrax, hal]
    simp
  | some v =>
    have hv := hlt v rfl
    have hrdx' := hrdx0 v rfl
    have hult : (reg m .rdx).ult (reg m .rbx) = decide (v < b.toNat) := by
      rw [hrdx', hrbx]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    have h32 : (BitVec.ofNat 64 v).setWidth 32 = BitVec.ofNat 32 v := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_mod_of_dvd _ (by decide)]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [hrax, hult, hal]
      by_cases hvb : v < b.toNat <;> simp [Option.filter, hvb]
    · rw [hrdx, hrdx', h32]
      by_cases hvb : v < b.toNat <;> simp [Option.filter, hvb] at hk
      rw [hk]

end

end ProverX64V3Clmul.Hints.FindProof
