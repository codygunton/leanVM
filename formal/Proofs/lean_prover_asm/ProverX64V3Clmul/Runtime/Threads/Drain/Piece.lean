import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
import ProverX64V3Clmul.Runtime.Threads.Spans
import ProverAsm.Runtime.LibcWitness.Steps

/-!
# The counter's accesses read in one piece (threads, `Atomic` for `drain`)

The other threads write `drain`'s counter, so its accesses cannot read bytes that stay put: `Atomic` asks nothing of
them only because each reads its word in one piece (`OnePiece`): one read span, the counter's 8 bytes, aligned.
Kraken's semantics of `movq 128(%rbx), %reg` asks read access for that span once (`MachineData.load`), and of
`lock xaddq %rsi, 128(%rbx)` read access once and write access once (`Effects.rmw`).

- `allS_read`, `allS_write`: an access of `n` bytes that does not wrap is one span;
- `stepS_of_interp`: one directive of positive size, as a step with its spans (`step1Acc_of_interp`);
- `one_load`, `one_xadd`: the loads (20, 57, 93) and the `lock xadd`s (48, 84) read one aligned span of 8 bytes.
-/

namespace ProverAsm.Threads.DrainWalk

open Kraken.X64 NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads.X64

/-- Spans' ends after the steps. -/
abbrev SPost := MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop

/-- **A read of `n` bytes at `addr` that does not wrap is one span**, from `addr` to `addr + n`. -/
theorem allS_read {P : SPost} {addr : BitVec 64} {n : Nat} {k : Unit → Effects}
    {rs ws : List (Std.Rco Kraken.AddressBound)} (hn : addr.toNat + n ≤ 2 ^ 64) (hn' : n < 2 ^ 64)
    (h : ∀ sp : Std.Rco Kraken.AddressBound, sp.lower.val = addr.toNat → sp.upper.val = addr.toNat + n →
      AllS P (k ()) (rs ++ [sp]) ws) :
    AllS P (Kraken.require_access .require_read_access addr (UInt64.ofNat n) k) rs ws := by
  have hb : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn'
  unfold Kraken.require_access
  have hle : addr.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size := by
    rw [hb]; simpa [UInt64.size] using hn
  simp only [hle, ↓reduceDIte]
  exact h _ rfl (by simp [hb])

/-- **A write of `n` bytes at `addr` that does not wrap is one span.** -/
theorem allS_write {P : SPost} {addr : BitVec 64} {n : Nat} {k : Unit → Effects}
    {rs ws : List (Std.Rco Kraken.AddressBound)} (hn : addr.toNat + n ≤ 2 ^ 64) (hn' : n < 2 ^ 64)
    (h : ∀ sp : Std.Rco Kraken.AddressBound, AllS P (k ()) rs (ws ++ [sp])) :
    AllS P (Kraken.require_access .require_write_access addr (UInt64.ofNat n) k) rs ws := by
  have hb : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn'
  unfold Kraken.require_access
  have hle : addr.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size := by
    rw [hb]; simpa [UInt64.size] using hn
  simp only [hle, ↓reduceDIte]
  exact h _

theorem allS_exec {P : SPost} {sp : Std.Rco Int64} {k : Unit → Effects} {rs ws : List (Std.Rco Kraken.AddressBound)}
    (h : AllS P (k ()) rs ws) : AllS P (.require_exec_access sp k) rs ws := h

/-- **A step reads one whole span, of the 8 bytes at `a`.** -/
abbrev OneSpan (a : BitVec 64) : SPost :=
  fun _ rs _ ↦ rs.length ≤ 1 ∧ ∀ sp ∈ rs, Whole sp = true ∧ ∀ q ∈ addrs sp, InRange a 8 q

/-- **One aligned read span of 8 bytes reads in one piece**, the 8 bytes at its start. -/
theorem one_whole {sp : Std.Rco Kraken.AddressBound} {a : BitVec 64} (h1 : sp.lower.val = a.toNat)
    (h2 : sp.upper.val = a.toNat + 8) (hal : a.toNat % 8 = 0) (hn : a.toNat + 8 ≤ 2 ^ 64) :
    [sp].length ≤ 1 ∧ ∀ sp' ∈ [sp], Whole sp' = true ∧ ∀ q ∈ addrs sp', InRange a 8 q := by
  refine ⟨by simp, fun sp' hsp ↦ ?_⟩
  rw [List.mem_singleton.mp hsp]
  have h2' : sp.upper.val - sp.lower.val = 8 := by rw [h1, h2]; omega
  have h3 : sp.lower.val % 8 = 0 := by rw [h1]; exact hal
  refine ⟨by simp only [Whole, h2', h3]; decide, fun q hq ↦ ?_⟩
  simp only [addrs, h2', List.mem_map, List.mem_range] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  rw [h1]
  unfold InRange
  have : (BitVec.ofNat 64 (a.toNat + i) - a).toNat = i := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : a.toNat + i < 2 ^ 64 := by have := hn; omega
    rw [Nat.mod_eq_of_lt this]
    have := a.isLt
    omega
  omega

/-- **One directive of positive size is one step with its spans** (`step1Acc_of_interp`). -/
theorem stepS_of_interp [Host] {d : Directive} {p : Program} {j : Nat} (hdp : (d :: p).IsInfixAt Host.prog j)
    (hz : 0 < Host.layout.size j) {post : SPost} {s : MachineData}
    (h : AllS post (d.interp s ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ (fun s' => .done ⟨s', Host.addrOf (j + 1)⟩)
      (fun a s' => .done ⟨s', a⟩)) [] []) :
    stepS Host.exe ⟨s, Host.addrOf j⟩ post := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  unfold stepS Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)]
  simp only [Directives.interp, hsucc] at h ⊢
  exact h

theorem addr_disp (x : BitVec 64) (d : Int64) :
    BitVec.zeroExtend 64 (BitVec.ofInt 64 (x.toInt + 0 + d.toInt)) = x + d.toBitVec := by
  rw [Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  exact BitVec.setWidth_eq _

theorem take_64_self (x : BitVec 64) : x.take 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.take, hk]

theorem ctr_addr {m : MachineData} : m.regs.rbx.toBitVec + 128 = reg m .rbx + BitVec.ofNat 64 poolCounter := rfl

theorem code20 : ParallelDrain.code[20]? = some ⸨dir| movq 128(%rbx), %rdx ⸩ := by decide +kernel
theorem code48 : ParallelDrain.code[48]? = some ⸨dir| lock xaddq %rsi, 128(%rbx) ⸩ := by decide +kernel
theorem code57 : ParallelDrain.code[57]? = some ⸨dir| movq 128(%rbx), %rax ⸩ := by decide +kernel
theorem code84 : ParallelDrain.code[84]? = some ⸨dir| lock xaddq %rsi, 128(%rbx) ⸩ := by decide +kernel
theorem code93 : ParallelDrain.code[93]? = some ⸨dir| movq 128(%rbx), %rax ⸩ := by decide +kernel

section
variable [Host] {k j : Nat} {m : MachineData}

theorem size_pos {d : Directive} {p : Program} (hk : (d :: p).IsInfixAt Host.prog j)
    (hd : ∃ i, d = .instr i) : 0 < Host.layout.size j := by
  obtain ⟨i, rfl⟩ := hd
  unfold Kraken.Layout.size
  rw [hk.cons.1]
  exact Host.layout.instrSize_pos _

/-- **A load of the counter reads one aligned span of 8 bytes** (20, 57, 93). -/
theorem one_load (hp : Placed ParallelDrain.code k)
    (hj : ParallelDrain.code[j]? = some ⸨dir| movq 128(%rbx), %rdx ⸩ ∨
      ParallelDrain.code[j]? = some ⸨dir| movq 128(%rbx), %rax ⸩)
    (hn : (reg m .rbx + BitVec.ofNat 64 poolCounter).toNat + 8 ≤ 2 ^ 64)
    (hal : (reg m .rbx + BitVec.ofNat 64 poolCounter).toNat % 8 = 0)
    (hmap : Mapped m.dmem (reg m .rbx + BitVec.ofNat 64 poolCounter) 8) :
    stepS Host.exe ⟨m, Host.addrOf (k + j)⟩ (OneSpan (reg m .rbx + BitVec.ofNat 64 poolCounter)) := by
  obtain ⟨v, hv⟩ := ProverAsm.Runtime.LibcWitness.loadInt_mapped hmap
  rcases hj with hj | hj <;>
  · have hk := Cfg.placed_infix hp hj
    refine stepS_of_interp hk (size_pos hk ⟨_, rfl⟩) ?_
    simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
      MachineData.load, MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, Reg64s.get64, BitVec.toAddressSize, BitVec.signed,
      take_64_self, addr_disp, Int64.toBitVec_ofNat]
    rw [ctr_addr]
    refine allS_exec (allS_read hn (by decide) fun sp h1 h2 ↦ ?_)
    simp only [show Width.W64.bytes = 8 from rfl, hv, MachineData.set]
    exact one_whole h1 h2 hal hn

/-- **A `lock xadd` of the counter reads one aligned span of 8 bytes** (48, 84). -/
theorem one_xadd (hp : Placed ParallelDrain.code k)
    (hj : ParallelDrain.code[j]? = some ⸨dir| lock xaddq %rsi, 128(%rbx) ⸩)
    (hn : (reg m .rbx + BitVec.ofNat 64 poolCounter).toNat + 8 ≤ 2 ^ 64)
    (hal : (reg m .rbx + BitVec.ofNat 64 poolCounter).toNat % 8 = 0)
    (hmap : Mapped m.dmem (reg m .rbx + BitVec.ofNat 64 poolCounter) 8) :
    stepS Host.exe ⟨m, Host.addrOf (k + j)⟩ (OneSpan (reg m .rbx + BitVec.ofNat 64 poolCounter)) := by
  obtain ⟨v, hv⟩ := ProverAsm.Runtime.LibcWitness.loadInt_mapped hmap
  have hk := Cfg.placed_infix hp hj
  refine stepS_of_interp hk (size_pos hk ⟨_, rfl⟩) ?_
  simp only [Directive.interp, Instr.interp, Operation.interp, MachineData.linear, MachineData.linearAt, AddrExpr.interp, ConstExpr.interp!, Reg64s.get64,
    BitVec.toAddressSize, BitVec.signed, take_64_self, addr_disp, Int64.toBitVec_ofNat, MachineData.rmw,
    Kraken.Effects.rmw]
  rw [ctr_addr]
  refine allS_exec (allS_read hn (by decide) fun sp h1 h2 ↦ allS_write hn (by decide) fun _ ↦ ?_)
  simp only [show Width.W64.bytes = 8 from rfl, hv]
  exact one_whole h1 h2 hal hn

/-- **Each of the counter's five accesses reads in one piece**, the counter's 8 bytes, from any memory in which the
counter's word is data, aligned and not wrapping. -/
theorem one_ctr (hp : Placed ParallelDrain.code k) (hj : j = 20 ∨ j = 48 ∨ j = 57 ∨ j = 84 ∨ j = 93)
    (hn : (reg m .rbx + BitVec.ofNat 64 poolCounter).toNat + 8 ≤ 2 ^ 64)
    (hal : (reg m .rbx + BitVec.ofNat 64 poolCounter).toNat % 8 = 0)
    (hmap : Mapped m.dmem (reg m .rbx + BitVec.ofNat 64 poolCounter) 8) :
    stepS Host.exe ⟨m, Host.addrOf (k + j)⟩ (OneSpan (reg m .rbx + BitVec.ofNat 64 poolCounter)) := by
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact one_load hp (.inl code20) hn hal hmap
  · exact one_xadd hp code48 hn hal hmap
  · exact one_load hp (.inr code57) hn hal hmap
  · exact one_xadd hp code84 hn hal hmap
  · exact one_load hp (.inr code93) hn hal hmap

end

end ProverAsm.Threads.DrainWalk
