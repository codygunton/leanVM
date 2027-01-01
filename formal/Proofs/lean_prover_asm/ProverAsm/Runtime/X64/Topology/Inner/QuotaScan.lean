module

public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
public import ProverAsm.Runtime.X64.Topology.PerfCores.WriteKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WriteKit
public import ProverAsm.Runtime.X64.Hrk.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `quota_v1`'s closure: the path as a C string

The path's `n` bytes, `n ≤ 383`, are in the frame at `A`, `472` bytes below RBP. The code writes a zero byte after them
(`store_run`) and looks for a zero byte in the `n + 1` (`scan_run`): byte by byte for a short path or up to an aligned
address, `16` bytes at a time, then the rest. It goes on to open the file, or to the error of a path with a zero byte.
What the bytes are does not matter; the loops end since each round goes further.
-/

namespace ProverAsm.Runtime.Topo.Inner.QuotaScan

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Runtime.CgroupQuotaV1 (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The registers the search changes. -/
abbrev cl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8]

sym_walk wStore := run code jumpTargets [74] 73 (wrS 1 [(.bin .add .W64 (.reg .rbp) (.reg .r15), 0, 472)] [])
sym_walk wStart := run code jumpTargets [79, 86] 74 (roS [] [] [] [] [])
sym_walk wLong := run code jumpTargets [114, 93] 86 (roS [] [] [] [] [])
sym_walk wShort := run code jumpTargets [79, 146, 160] 79
  (roS [1] [] [] [(.bin .add .W64 (.reg .rbp) (.reg .rdx), 0, 472)] [])
sym_walk wHead := run code jumpTargets [114, 146, 120] 114
  (roS [1] [] [] [(.bin .add .W64 (.reg .rbp) (.reg .rdx), 0, 472)] [])
sym_walk wConst := run code jumpTargets [97] 93
  (roS [16] [(".LCPI1110_0", 0)] [(.bin .and .W64 (.ptr 0 0) (.lit 15), 1)] [] [])
sym_walk wVec := run code jumpTargets [97, 123] 97
  (roS [16] [] [] [(.bin .add .W64 (.reg .rbp) (.reg .rcx), 0, 472)] [.mm0])
sym_walk wAfter := run code jumpTargets [93, 123] 120 (roS [] [] [] [] [])
sym_walk wRest := run code jumpTargets [130, 160] 123 (roS [] [] [] [] [])
sym_walk wTail := run code jumpTargets [130, 144, 160] 130
  (roS [1] [] [] [(.bin .add .W64 (.reg .rsi) (.reg .rdx), 0, 0)] [])
sym_walk wFound0 := run code jumpTargets [146] 144 (roS [] [] [] [] [])
sym_walk wFound := run code jumpTargets [149, 160] 146 (roS [] [] [] [] [])

end

public section

/-- An address below RBP, as the code computes it. -/
theorem cancel {A x c d : BitVec 64} (h : c + d = 0#64) : c + (x + (A + d)) = A + x := by
  rw [← BitVec.add_assoc x, BitVec.add_comm c, BitVec.add_assoc (x + A), BitVec.add_comm d, h, BitVec.add_zero,
    BitVec.add_comm]

/-- An address below RBP. -/
theorem below {A x b : BitVec 64} (hb : b = A + BitVec.ofNat 64 472) :
    b + x = A + x + BitVec.ofInt 64 472 := by
  rw [hb, add_swap3]
  rfl

section
variable [Host] {k n : Nat} {st : MachineState} {A : BitVec 64}

/-- **The zero byte after the path.** -/
theorem store_run (hp : NativeRustcX64.Placed code k) (hrd : Rd st.data.dmem A (n + 1)) (hn : n ≤ 383)
    (hA : reg st.data .rbp = A + BitVec.ofNat 64 472) (hN : (reg st.data .r15).toNat = n)
    (hpc : st.pc = Host.addrOf (k + 73)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 74) ∧
      Wr [] (InRange (A + BitVec.ofNat 64 n) 1) st.data st'.data ∧
      st'.data.dmem.get? (A + BitVec.ofNat 64 n) = some 0) st := by
  have hr := hrd.sub (o := n) (k := 1) (by omega) (by omega)
  have hx : reg st.data .r15 = BitVec.ofNat 64 n := by rw [← hN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hwf := wrE_wf hr
  refine walk_cases hp wStore hwf (fun lf hlf ↦ ?_) hpc (wrE_match ⟨?_, trivial⟩) fun lf hlf st' h ↦ ?_
  · rw [List.mem_singleton] at hlf
    subst hlf
    trivial
  · show (Sym.bin .add .W64 (.reg .rbp) (.reg .r15)).eval _ = (wrE st.data (A + BitVec.ofNat 64 n) 1).base 0 + _
    rw [Env.base_eq (b := A + BitVec.ofNat 64 n) (n := 1) rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, wrE_regs]
    rw [hx]
    exact below hA
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hs⟩ := h
  refine .done _ ⟨hs, ⟨hm.kept_ro hwf, ?_, hm.df, fun r _ ↦ ?_⟩, ?_⟩
  · refine (hm.sameOutside_within hwf (lim := [(0, 0, 1)]) (by decide +kernel)).mono fun p ⟨q, hq, b, sz, hb, h1,
      h2⟩ ↦ ?_
    rw [List.mem_singleton] at hq
    subst hq
    obtain ⟨-, rfl, rfl⟩ := wrE_region hb
    have h1 : (A + BitVec.ofNat 64 n).toNat + 0 ≤ p.toNat := h1
    have h2 : p.toNat < (A + BitVec.ofNat 64 n).toNat + 1 := h2
    unfold InRange
    rw [nsub (by omega)]
    omega
  · exact hm.regs r (.reg r) (by cases r <;> rfl)
  · have hz : ((Sym.lit 0).eval (wrE st.data (A + BitVec.ofNat 64 n) 1)).toNat = 0 := by
      rw [Sym.eval]
      decide
    have h := (Hrk.word_written hm (r := 0) (o := 0) (n := 1) (b := A + BitVec.ofNat 64 n) (sz := 1) rfl (by decide)
      (v := .lit 0) (by decide +kernel) (by rw [hz]; decide)).byte (i := 0) (by decide)
    rw [hz, BitVec.add_zero, BitVec.add_zero] at h
    exact h.trans (by decide)

/-- **A zero byte in a path of at most `14` bytes**: from directive `79`, the counter RDX, RAX the last count; to `160`
past the last byte,
or to `146` at a zero byte. -/
theorem short_run (hp : NativeRustcX64.Placed code k) {m i0 : Nat} (hm : m < 2 ^ 64) (hrd : Rd st.data.dmem A m) (hi : i0 < m)
    (hA : reg st.data .rbp = A + BitVec.ofNat 64 472) (hC : reg st.data .rdx = 0#64 + BitVec.ofNat 64 i0)
    (hL : reg st.data .rax = 0#64 + BitVec.ofNat 64 m) (hpc : st.pc = Host.addrOf (k + 79)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdx] st.data st'.data ∧
      (st'.pc = Host.addrOf (k + 160) ∨ st'.pc = Host.addrOf (k + 146))) st := by
  refine loop (fun μ s ↦ Kp [.rdx] st.data s.data ∧ ∃ i, i < m ∧ μ = m - i ∧
      reg s.data .rdx = 0#64 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 79)) ?_ ⟨Kp.refl _, i0, hi, rfl, hC, hpc⟩
  clear hi hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hC, hpc⟩
  have hA : reg s.data .rbp = A + BitVec.ofNat 64 472 := by rw [hk.regs .rbp rfl]; exact hA
  have hB : A + reg s.data .rdx = A + BitVec.ofNat 64 i := by rw [hC, BitVec.zero_add]
  have hL : reg s.data .rax = 0#64 + BitVec.ofNat 64 m := by rw [hk.regs .rax rfl]; exact hL
  refine ro_walk hp wShort (by decide +kernel) [.rdx] (by decide +kernel) hpc
    [(A + reg s.data .rdx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨by evalb; exact below hA, trivial⟩
    ⟨fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk.trans hk', .inr hs⟩), fun st' hr hc hs hk' ↦ ?_,
      fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk.trans hk', .inl hs⟩), trivial⟩
  have e := (hr .rdx _ rfl).trans reg_inc
  have hC' : reg st'.data .rdx = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
  have c1 := hc.1
  evalb at c1
  have x : reg s.data .rdx + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
  have hne : i + 1 ≠ m := fun h ↦ by
    subst h
    exact c1 (hL.trans x.symm)
  exact .done _ (.inr ⟨m - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, hC', hs⟩)

/-- **A zero byte up to an aligned address**: from directive `114`, the counter RDX, RCX the last count; to `120`
past the last byte,
or to `146` at a zero byte. -/
theorem head_run (hp : NativeRustcX64.Placed code k) {m i0 : Nat} (hm : m < 2 ^ 64) (hrd : Rd st.data.dmem A m) (hi : i0 < m)
    (hA : reg st.data .rbp = A + BitVec.ofNat 64 472) (hC : reg st.data .rdx = 0#64 + BitVec.ofNat 64 i0)
    (hL : reg st.data .rcx = 0#64 + BitVec.ofNat 64 m) (hpc : st.pc = Host.addrOf (k + 114)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdx] st.data st'.data ∧
      (st'.pc = Host.addrOf (k + 120) ∨ st'.pc = Host.addrOf (k + 146))) st := by
  refine loop (fun μ s ↦ Kp [.rdx] st.data s.data ∧ ∃ i, i < m ∧ μ = m - i ∧
      reg s.data .rdx = 0#64 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 114)) ?_ ⟨Kp.refl _, i0, hi, rfl, hC, hpc⟩
  clear hi hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hC, hpc⟩
  have hA : reg s.data .rbp = A + BitVec.ofNat 64 472 := by rw [hk.regs .rbp rfl]; exact hA
  have hB : A + reg s.data .rdx = A + BitVec.ofNat 64 i := by rw [hC, BitVec.zero_add]
  have hL : reg s.data .rcx = 0#64 + BitVec.ofNat 64 m := by rw [hk.regs .rcx rfl]; exact hL
  refine ro_walk hp wHead (by decide +kernel) [.rdx] (by decide +kernel) hpc
    [(A + reg s.data .rdx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨by evalb; exact below hA, trivial⟩
    ⟨fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk.trans hk', .inr hs⟩), fun st' hr hc hs hk' ↦ ?_,
      fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk.trans hk', .inl hs⟩), trivial⟩
  have e := (hr .rdx _ rfl).trans reg_inc
  have hC' : reg st'.data .rdx = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
  have c1 := hc.1
  evalb at c1
  have x : reg s.data .rdx + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
  have hne : i + 1 ≠ m := fun h ↦ by
    subst h
    exact c1 (hL.trans x.symm)
  exact .done _ (.inr ⟨m - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, hC', hs⟩)

/-- **A zero byte in the rest of the path**: from directive `130`, the counter RDX, RAX the last count, RSI the
address; to `160` past the last byte, or to `144` at a zero byte. -/
theorem tail_run (hp : NativeRustcX64.Placed code k) {m i0 : Nat} (hm : m < 2 ^ 64) (hrd : Rd st.data.dmem A m) (hi : i0 < m)
    (hA : reg st.data .rsi = A) (hC : reg st.data .rdx = 0#64 + BitVec.ofNat 64 i0)
    (hL : reg st.data .rax = 0#64 + BitVec.ofNat 64 m) (hpc : st.pc = Host.addrOf (k + 130)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdx] st.data st'.data ∧
      (st'.pc = Host.addrOf (k + 160) ∨ st'.pc = Host.addrOf (k + 144))) st := by
  refine loop (fun μ s ↦ Kp [.rdx] st.data s.data ∧ ∃ i, i < m ∧ μ = m - i ∧
      reg s.data .rdx = 0#64 + BitVec.ofNat 64 i ∧ s.pc = Host.addrOf (k + 130)) ?_ ⟨Kp.refl _, i0, hi, rfl, hC, hpc⟩
  clear hi hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hC, hpc⟩
  have hA : reg s.data .rsi = A := by rw [hk.regs .rsi rfl]; exact hA
  have hB : reg s.data .rsi + reg s.data .rdx = A + BitVec.ofNat 64 i := by rw [hA, hC, BitVec.zero_add]
  have hL : reg s.data .rax = 0#64 + BitVec.ofNat 64 m := by rw [hk.regs .rax rfl]; exact hL
  refine ro_walk hp wTail (by decide +kernel) [.rdx] (by decide +kernel) hpc
    [(reg s.data .rsi + reg s.data .rdx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk.trans hk', .inr hs⟩), fun st' hr hc hs hk' ↦ ?_,
      fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk.trans hk', .inl hs⟩), trivial⟩
  have e := (hr .rdx _ rfl).trans reg_inc
  have hC' : reg st'.data .rdx = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
  have c1 := hc.1
  evalb at c1
  have x : reg s.data .rdx + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
  have hne : i + 1 ≠ m := fun h ↦ by
    subst h
    exact c1 (hL.trans x.symm)
  exact .done _ (.inr ⟨m - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, hC', hs⟩)

/-- **`16` bytes at a time**: from directive `97`, RCX a position at most `n - 15`, which is in RDX; to `123`, the
position at most `n + 1`. -/
theorem vec_run (hp : NativeRustcX64.Placed code k) (hn : n ≤ 383) (h15 : 15 ≤ n) (hrd : Rd st.data.dmem A (n + 1))
    (hA : reg st.data .rbp = A + BitVec.ofNat 64 472) (hL : (reg st.data .rdx).toNat = n - 15)
    (hi : (reg st.data .rcx).toNat ≤ n - 15) (hpc : st.pc = Host.addrOf (k + 97)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rcx, .rdi, .r8] st.data st'.data ∧ st'.pc = Host.addrOf (k + 123) ∧
      (reg st'.data .rcx).toNat ≤ n + 1) st := by
  refine loop (fun μ s ↦ Kp [.rcx, .rdi, .r8] st.data s.data ∧ μ = n + 1 - (reg s.data .rcx).toNat ∧
      (reg s.data .rcx).toNat ≤ n - 15 ∧ s.pc = Host.addrOf (k + 97)) ?_ ⟨Kp.refl _, rfl, hi, hpc⟩
  clear hi hpc
  rintro μ s ⟨hk, rfl, hi, hpc⟩
  have hL : (reg s.data .rdx).toNat = n - 15 := by rw [hk.regs .rdx rfl]; exact hL
  have hA : reg s.data .rbp = A + BitVec.ofNat 64 472 := by rw [hk.regs .rbp rfl]; exact hA
  have hlt := (reg s.data .rdx).isLt
  have ha : A + reg s.data .rcx = A + BitVec.ofNat 64 (reg s.data .rcx).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ro_walk hp wVec (by decide +kernel) [.rcx, .rdi, .r8] (by decide +kernel) hpc
    [(A + reg s.data .rcx, 16)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [ha, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨by evalb; exact below hA, trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · have e : reg st'.data .rcx = reg s.data .rcx := hr .rcx _ rfl
    exact .done _ (.inl ⟨hk.trans hk', hs, by rw [e]; omega⟩)
  · have e := hr .rcx _ rfl
    have c1 := hc.1
    evals at e c1
    have x : (BitVec.ofNat 64 16 + reg s.data .rcx).toNat = (reg s.data .rcx).toNat + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    rw [x, hL] at c1
    exact .done _ (.inr ⟨n + 1 - ((reg s.data .rcx).toNat + 16), by omega, hk.trans hk', by rw [e, x],
      by rw [e, x]; omega, hs⟩)
  · have e := hr .rcx _ rfl
    evals at e
    have x : (BitVec.ofNat 64 16 + reg s.data .rcx).toNat = (reg s.data .rcx).toNat + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    exact .done _ (.inl ⟨hk.trans hk', hs, by rw [e, x]; omega⟩)

/-- The search's ends. -/
@[expose] def Ends (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  Kp cl m st.data ∧ (st.pc = Host.addrOf (k + 149) ∨ st.pc = Host.addrOf (k + 160))

/-- From a zero byte: whether it is the last. -/
theorem found_run (hp : NativeRustcX64.Placed code k) {m : MachineData} (hk : Kp cl m st.data)
    (hpc : st.pc = Host.addrOf (k + 146)) :
    Eventually (step1 Host.exe) (Ends k m) st :=
  ro_walk hp wFound (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun _ _ _ hs hk' ↦ .done _ ⟨hk.trans hk', .inr hs⟩, fun _ _ _ hs hk' ↦ .done _ ⟨hk.trans hk', .inl hs⟩, trivial⟩

/-- From the last part, RCX at most `n + 1`. -/
theorem rest_run (hp : NativeRustcX64.Placed code k) {m : MachineData} (_hn : n ≤ 383) (hrd : Rd st.data.dmem A (n + 1))
    (hA : reg st.data .rbp = A + BitVec.ofNat 64 472) (hX : (reg st.data .rax).toNat = n + 1)
    (hi : (reg st.data .rcx).toNat ≤ n + 1) (hk : Kp cl m st.data) (hpc : st.pc = Host.addrOf (k + 123)) :
    Eventually (step1 Host.exe) (Ends k m) st := by
  refine ro_walk hp wRest (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun _ _ _ hs hk' ↦ .done _ ⟨hk.trans hk', .inr hs⟩, fun s1 hr hc hs hk1 ↦ ?_, trivial⟩
  have c1 := hc.1
  evals at c1
  have ha := (hr .rax _ rfl)
  have hs1 := (hr .rsi _ rfl)
  evals at ha hs1
  have hw : (reg s1.data .rax).toNat = n + 1 - (reg st.data .rcx).toNat := by rw [ha, nsub (by omega)]; omega
  have hb : reg s1.data .rsi = A + BitVec.ofNat 64 (reg st.data .rcx).toNat := by
    rw [hs1, hA, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact cancel (by decide)
  have hk2 := hk.trans hk1
  refine Eventually.bind (tail_run hp (A := reg s1.data .rsi) (m := n + 1 - (reg st.data .rcx).toNat) (i0 := 0)
    (by omega) (by rw [hb, hk1.mem]; exact hrd.sub (by omega) (by omega)) (by omega) rfl (hr .rdx _ rfl) (word_eq hw)
    hs) fun s2 ⟨hk3, h⟩ ↦ ?_
  have hk4 := hk2.trans (hk3.widen (by decide +kernel))
  rcases h with h | h
  · exact .done _ ⟨hk4, .inr h⟩
  · exact ro_walk hp wFound0 (by decide +kernel) cl (by decide +kernel) h [] trivial rfl trivial trivial trivial trivial
      ⟨fun s3 _ _ hs3 hk5 ↦ found_run hp (hk4.trans hk5) hs3, trivial⟩

/-- From the vector loop's constant. -/
theorem const_run (hp : NativeRustcX64.Placed code k) {m : MachineData} (hn : n ≤ 383) (h15 : 15 ≤ n)
    (hrd : Rd st.data.dmem A (n + 1)) (hc3 : Rd st.data.dmem (Kraken.label! ".LCPI1110_0").toBitVec 16)
    (hal : (Kraken.label! ".LCPI1110_0").toBitVec.toNat % 16 = 0) (hA : reg st.data .rbp = A + BitVec.ofNat 64 472)
    (hX : (reg st.data .rax).toNat = n + 1) (hD : (reg st.data .rdx).toNat = n - 15)
    (hi : (reg st.data .rcx).toNat ≤ n - 15) (hk : Kp cl m st.data) (hpc : st.pc = Host.addrOf (k + 93)) :
    Eventually (step1 Host.exe) (Ends k m) st := by
  refine ro_walk hp wConst (by decide +kernel) [.rsi] (by decide +kernel) hpc
    [((Kraken.label! ".LCPI1110_0").toBitVec, 16)]
    ⟨rfl, trivial⟩ rfl ⟨hc3, trivial⟩ ⟨rfl, trivial⟩ ⟨aligned_bound (k := 4) (by decide) hal, trivial⟩ trivial
    ⟨fun s1 _ _ hs hk1 ↦ ?_, trivial⟩
  refine Eventually.bind (vec_run hp hn h15 (by rw [hk1.mem]; exact hrd) (by rw [hk1.regs .rbp rfl]; exact hA)
    (by rw [hk1.regs .rdx rfl]; exact hD) (by rw [hk1.regs .rcx rfl]; exact hi) hs) fun s2 ⟨hk2, h2, h3⟩ ↦ ?_
  exact rest_run hp hn (by rw [hk2.mem, hk1.mem]; exact hrd)
    (by rw [hk2.regs .rbp rfl, hk1.regs .rbp rfl]; exact hA) (by rw [hk2.regs .rax rfl, hk1.regs .rax rfl]; exact hX) h3
    ((hk.trans (hk1.widen (by decide +kernel))).trans (hk2.widen (by decide +kernel))) h2

omit [Host] in
/-- `n - 15`, as the code computes it. -/
theorem sub15 {x : BitVec 64} (hx : x.toNat = n) (h15 : 15 ≤ n) :
    (x + BitVec.ofNat 64 18446744073709551601).toNat = n - 15 := by
  rw [nneg (j := 15) (by decide) (by decide) (by omega), hx]

/-- **The search for a zero byte**, from the byte after the path. -/
theorem scan_run (hp : NativeRustcX64.Placed code k) (hn : n ≤ 383) (hrd : Rd st.data.dmem A (n + 1))
    (hc3 : Rd st.data.dmem (Kraken.label! ".LCPI1110_0").toBitVec 16)
    (hal : (Kraken.label! ".LCPI1110_0").toBitVec.toNat % 16 = 0) (hA : reg st.data .rbp = A + BitVec.ofNat 64 472)
    (hB : reg st.data .r12 = A) (hN : (reg st.data .r15).toNat = n) (hpc : st.pc = Host.addrOf (k + 74)) :
    Eventually (step1 Host.exe) (Ends k st.data) st := by
  have inc : ∀ {s : MachineState}, reg s.data .rax = (Sym.bin .add .W64 (.reg .r15) (.lit 1)).eval (roE st.data []) →
      (reg s.data .rax).toNat = n + 1 := fun {s} h ↦ by
    rw [h, reg_inc, roE_regs, ninc (by omega), hN]
  refine ro_walk hp wStart (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun s1 hr hc hs hk1 ↦ ?_, fun s1 hr hc hs hk1 ↦ ?_, trivial⟩
  · -- More than 14 bytes.
    have h15 : 15 ≤ n := by
      have c1 := hc.1
      evals at c1
      rw [hN, nlit (by omega)] at c1
      omega
    have hx1 := inc (hr .rax _ rfl)
    have hA1 : reg s1.data .rbp = A + BitVec.ofNat 64 472 := by rw [hk1.regs .rbp rfl]; exact hA
    have hB1 : reg s1.data .r12 = A := by rw [hk1.regs .r12 rfl]; exact hB
    have hN1 : (reg s1.data .r15).toNat = n := by rw [hk1.regs .r15 rfl]; exact hN
    refine ro_walk hp wLong (by decide +kernel) cl (by decide +kernel) hs [] trivial rfl trivial trivial trivial trivial
      ⟨fun s2 hr2 hc2 hs2 hk2 ↦ ?_, fun s2 hr2 hc2 hs2 hk2 ↦ ?_, trivial⟩
    · -- Up to an aligned address.
      have hk3 := hk1.trans hk2
      have hrd2 : Rd s2.data.dmem A (n + 1) := by rw [hk3.mem]; exact hrd
      have hA2 : reg s2.data .rbp = A + BitVec.ofNat 64 472 := by rw [hk2.regs .rbp rfl]; exact hA1
      have hx2 : reg s2.data .rax = reg s1.data .rax := hr2 .rax _ rfl
      have hN2 : (reg s2.data .r15).toNat = n := by rw [hk2.regs .r15 rfl]; exact hN1
      have e7 : A + BitVec.ofNat 64 472 + BitVec.ofNat 64 18446744073709551151 = A + BitVec.ofNat 64 7 := by
        rw [BitVec.add_assoc,
          show BitVec.ofNat 64 472 + BitVec.ofNat 64 18446744073709551151 = BitVec.ofNat 64 7 by decide]
      have hc7 : reg s2.data .rcx = ((A + BitVec.ofNat 64 7) &&& BitVec.ofNat 64 18446744073709551608) - A := by
        refine (hr2 .rcx _ rfl).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, roE_regs]
        rw [hA1, hB1, e7]
      have hw := hrd.2
      unfold NoWrap at hw
      have h7 : (reg s2.data .rcx).toNat ≤ 7 := by rw [hc7]; exact up8 (by omega) (by decide)
      have h0 : 0 < (reg s2.data .rcx).toNat := by
        rw [hc7]
        refine sub_pos fun h ↦ ?_
        have c2 := hc2.1
        simp only [Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, roE_regs] at c2
        rw [hA1, hB1, e7, BitVec.eq_of_toNat_eq h] at c2
        simp at c2
      refine Eventually.bind (head_run hp (A := A) (m := (reg s2.data .rcx).toNat) (i0 := 0) (by omega)
        (hrd2.take (by omega)) h0 hA2 (hr2 .rdx _ rfl) (word_eq rfl) hs2) fun s3 ⟨hk4, h3⟩ ↦ ?_
      have hk5 := hk3.trans (hk4.widen (cl' := cl) (by decide +kernel))
      rcases h3 with h3 | h3
      rotate_left
      · exact found_run hp hk5 h3
      have hc3' : reg s3.data .rcx = reg s2.data .rcx := hk4.regs .rcx rfl
      refine ro_walk hp wAfter (by decide +kernel) cl (by decide +kernel) h3 [] trivial rfl trivial trivial trivial
        trivial ⟨fun s4 hr4 hc4 hs4 hk6 ↦ ?_, fun s4 hr4 hc4 hs4 hk6 ↦ ?_, trivial⟩
      all_goals
        have hd4 : (reg s4.data .rdx).toNat = n - 15 := by
          refine (congrArg BitVec.toNat (hr4 .rdx _ rfl)).trans ?_
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, roE_regs]
          exact sub15 (by rw [hk4.regs .r15 rfl]; exact hN2) h15
        have hc4' : reg s4.data .rcx = reg s2.data .rcx := (hr4 .rcx _ rfl).trans hc3'
        have hx4 : (reg s4.data .rax).toNat = n + 1 := by
          rw [show reg s4.data .rax = reg s3.data .rax from hr4 .rax _ rfl, hk4.regs .rax rfl, hx2]
          exact hx1
        have hA4 : reg s4.data .rbp = A + BitVec.ofNat 64 472 := by
          rw [hk6.regs .rbp rfl, hk4.regs .rbp rfl]; exact hA2
        have hrd4 : Rd s4.data.dmem A (n + 1) := by rw [hk6.mem, hk4.mem]; exact hrd2
      · refine const_run hp hn h15 hrd4 (by rw [(hk5.trans hk6).mem]; exact hc3) hal hA4 hx4 hd4 ?_
          (hk5.trans hk6) hs4
        have c4 := hc4.1
        have ed : (Sym.bin .add .W64 (.reg .r15) (.lit 18446744073709551601)).eval (roE s3.data []) =
          reg s4.data .rdx := (hr4 .rdx _ rfl).symm
        simp only [SBool.eval, CmpOp.apply, low_W64, ed, Bool.or_eq_true, ult_t, beq_t] at c4
        rw [show (Sym.reg .rcx).eval (roE s3.data []) = reg s4.data .rcx from (hr4 .rcx _ rfl).symm] at c4
        omega
      · exact rest_run hp hn hrd4 hA4 hx4 (by rw [hc4']; omega) (hk5.trans hk6) hs4
    · -- The address is aligned.
      have hk3 := hk1.trans hk2
      refine const_run hp hn h15 (by rw [hk3.mem]; exact hrd) (by rw [hk3.mem]; exact hc3) hal
        (by rw [hk2.regs .rbp rfl]; exact hA1)
        (by rw [show reg s2.data .rax = reg s1.data .rax from hr2 .rax _ rfl]; exact hx1) ?_ ?_ hk3 hs2
      · refine (congrArg BitVec.toNat (hr2 .rdx _ rfl)).trans ?_
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, roE_regs]
        exact sub15 hN1 h15
      · rw [show reg s2.data .rcx = 0#64 from hr2 .rcx _ rfl]
        exact Nat.zero_le _
  · refine Eventually.bind (short_run hp (A := A) (m := n + 1) (i0 := 0) (by omega) (by rw [hk1.mem]; exact hrd)
      (Nat.succ_pos _) (by rw [hk1.regs .rbp rfl]; exact hA) (hr .rdx _ rfl) (word_eq (inc (hr .rax _ rfl))) hs)
      fun s2 ⟨hk2, h⟩ ↦ ?_
    have hk3 := hk1.trans (hk2.widen (by decide +kernel))
    rcases h with h | h
    · exact .done _ ⟨hk3, .inr h⟩
    · exact found_run hp hk3 h

end

end

end ProverAsm.Runtime.Topo.Inner.QuotaScan
