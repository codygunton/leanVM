module

public import ProverX64V3Clmul.Ntt.Transform.HaStart
public import ProverX64V3Clmul.Ntt.Transform.MdDeep
import ProverAsm.Heavy

/-!
# `transform`: from the code after the passes to `hand_over`

Without a deep pass, the code from 820 on ends at directive 1160 (`Call.AtM`, cut `c1160m`, `Call.NoDeep`).
`hand_over` starts there with `Call.OverAt`. `Call.AtM.over` is the step between the two: the cut knows the registers
and the frame's words, and the rows before the deep layers are the codeword's.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

public section

/-- The registers at 1160. -/
theorem c1160_regs : c1160m.S.reg .rsp = some (.ptr 0 8) ∧ c1160m.S.reg .rdx = some (.var 26) ∧
    c1160m.S.reg .rbp = some (.var 84) ∧ c1160m.S.reg .r13 = some (.var 87) := by
  decide +kernel

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64}

/-- **The return address is the entry's** at a cut that does not know its slot as written. -/
theorem ret_same (hp : Pre c) (hit : c.ItOk it) {B : Cut2} (hBr : B.rs = gaRs) (hBd : B.dirty = dirtyM)
    {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option (BitVec 64 → Prop)} {g : Nat → BitVec 64}
    {s : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) B P g s rel) (h81 : g 81 = it) {q : BitVec 64}
    (hq : InRange (rspOf c.m0) 8 q) : s.data.dmem.get? q = c.m0.dmem.get? q := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  have hnw : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  have e : rspOf c.m0 = c.fbase + 624#64 := by
    show rspOf c.m0 = rspOf c.m0 - 624#64 + 624#64
    bv_omega
  rw [e] at hq
  have q1 : InRange c.fbase 632 q := by
    unfold InRange at hq ⊢
    bv_omega
  have q2 : ¬ InRange c.fbase 624 q := by
    unfold InRange at hq ⊢
    bv_omega
  have hreg : InRegions c.regs q :=
    ⟨(rspOf c.m0 - BitVec.ofNat 64 fsz, fsz + 16), List.mem_cons_self,
      Nat.lt_of_lt_of_le q1 (show 632 ≤ 624 + 16 by decide)⟩
  have hst : scratchRet c.m0 c.S q := hp.fr_stk q1
  obtain ⟨rs, -, -, hsrc, -, -, hR, -⟩ := hp.argRegions
  refine hA.frame q fun hx => ?_
  rcases hx with hx | hx | hx | hx
  · rw [hBd] at hx
    rcases Call.ws_of_lim (k := k) hBr h17 h8 h81 hx with hx | hx | hx
    · exact q2 hx
    · exact (region_off hp hR hsrc hx).1 hst
    · exact hit.1 (eq_one hx ▸ hreg)
  · exact hx
  · exact hx hreg
  · exact ProverAsm.Runtime.not_none_of_some (hp.stk_some hst) hx

/-- **At 1160 with every layer done**, the facts that `hand_over` starts with. -/
theorem Call.AtM.over (hp : Pre c) (hit : c.ItOk it) {s : MachineState} (h : c.AtM k it c1160m c.NoDeep s) :
    ∃ σ ls, c.OverAt it ls σ s.data ∧ s.pc = Host.addrOf (k + 1160) := by
  obtain ⟨g, σ, ls, hA, hL, hR⟩ := h
  have hT := hA.p.1
  have hD := hA.p.2
  obtain ⟨_, _, -, hrdx, -, hrcx, -⟩ := hp.args
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (c1160m.envAt k g s.data).base 0 = c.fbase :=
    (Env.base_eq (regions_at (A := c1160m) (j := 17) (n := fsz + 8) rfl)).trans h17
  have b1 : (c1160m.envAt k g s.data).base 1 = c.a.win :=
    (Env.base_eq (regions_at (A := c1160m) (j := Reg64.rdx.idx) (n := 33) rfl)).trans
      ((hA.fixed.regs .rdx).trans hrdx)
  have b4 : (c1160m.envAt k g s.data).base 4 = reg c.m0 .rdi :=
    (Env.base_eq (regions_at (A := c1160m) (j := Reg64.rdi.idx) (n := 48) rfl)).trans (hA.fixed.regs .rdi)
  have b7 : (c1160m.envAt k g s.data).base 7 = it :=
    (Env.base_eq (regions_at (A := c1160m) (j := 81) (n := 1) rfl)).trans hT.addr
  have W : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ c1160m.words →
      WordAt s.data.dmem (c.fr o) 8 (v.eval (c1160m.envAt k g s.data)).toNat := fun {o v} hw =>
    ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
      have h := frame_known rfl hA hw i hi
      rwa [← c.fr_off o i] at h)
  have num : ∀ {o j n : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c1160m.words → (g j).toNat = n →
      WordAt s.data.dmem (c.fr o) 8 n := fun hw hn => hn ▸ W hw
  have fix : ∀ {o : Nat} (r : Reg64), (⟨0, o, 8, .var r.idx⟩ : Write) ∈ c1160m.words →
      WordAt s.data.dmem (c.fr o) 8 (reg c.m0 r).toNat := fun r hw =>
    num hw (congrArg BitVec.toNat (hA.fixed.regs r))
  obtain ⟨r1, r2, r3, r4⟩ := c1160_regs
  refine ⟨σ, ls, {
    rsp := (hA.m.regs .rsp _ r1).trans ?_
    df := hT.df
    deep := (congrArg BitVec.toNat (hA.m.regs .rdx _ r2)).trans hT.deepStart
    over := hD.full
    sinkVt := (hA.m.regs .r13 _ r4).trans hD.vtable
    flag := (congrArg (fun x : BitVec 64 => x.toNat % 256) (hA.m.regs .rbp _ r3)).trans hD.defer
    clear := ?_
    late := hL
    rows := hR.codeword hp hD.full
    winAt := ?_
    sink := ?_
    ret := fun q hq => ret_same hp hit rfl rfl hA hT.addr hq
    saved := ?_
    res := ?_
    plan := ⟨planFit (2 ^ 17) c.a.numNtts, ?_, ?_⟩ }, hA.pc⟩
  · show (c1160m.envAt k g s.data).base 0 + BitVec.ofInt 64 8 = c.fbase + 8#64
    rw [b0]
    rfl
  · have h := hA.m.known ⟨7, 0, 1, .lit 0⟩ (by decide +kernel) 0 (by decide)
    have e : Sym.byteOf ((Sym.lit 0).eval (c1160m.envAt k g s.data)) 0 = 0 := by
      show Sym.byteOf (BitVec.ofNat 64 0) 0 = 0
      decide
    have a : (c1160m.envAt k g s.data).base 7 + BitVec.ofNat 64 (0 + 0) = it := by
      rw [b7]
      exact BitVec.add_zero _
    rw [← a]
    exact h.trans (congrArg some e)
  · have h := W (o := 24) (v := .ptr 1 0) (by decide +kernel)
    have e : (Sym.ptr 1 0).eval (c1160m.envAt k g s.data) = c.a.win := by
      show (c1160m.envAt k g s.data).base 1 + BitVec.ofInt 64 0 = _
      rw [b1]
      exact BitVec.add_zero _
    rwa [e] at h
  · have h := fix (o := 312) .r9 (by decide +kernel)
    have e : reg c.m0 .r9 = c.a.sink.data := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h9,
        -⟩ := hp.pre
      exact h9
    rwa [e] at h
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fix .rbx (by decide +kernel)
    · exact fix .r12 (by decide +kernel)
    · exact fix .r13 (by decide +kernel)
    · exact fix .r14 (by decide +kernel)
    · exact fix .r15 (by decide +kernel)
    · exact fix .rbp (by decide +kernel)
  · have h := W (o := 528) (v := .ptr 4 0) (by decide +kernel)
    have e : (Sym.ptr 4 0).eval (c1160m.envAt k g s.data) = reg c.m0 .rdi := by
      show (c1160m.envAt k g s.data).base 4 + BitVec.ofInt 64 0 = _
      rw [b4]
      exact BitVec.add_zero _
    rwa [e] at h
  · rw [← hT.maxG]
    exact (g 27).isLt
  · have h2 : (g 2).toNat = c.a.start := (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact num (o := 32) (by decide +kernel) hT.logD
    · exact num (o := 72) (by decide +kernel) hT.num
    · exact num (o := 136) (by decide +kernel) h2
    · exact num (o := 64) (by decide +kernel) hT.deepStart
    · exact num (o := 168) (by decide +kernel) hT.maxG

end

end

#guard_axioms Call.AtM.over

end ProverX64V3Clmul.Ntt.Transform
