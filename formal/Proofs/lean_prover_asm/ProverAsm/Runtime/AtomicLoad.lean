module

public import ProverAsm.Runtime.Realize
public import Elf.X64.Sym.Cfg.Step1
public import Elf.X64.Sym.WalkIn
import ProverAsm.Heavy

/-!
# A load of a shared word as the end of a segment

A `Once` word is in no footprint while a call on it is open, and other claims can write it. So the code's own load of it
is no step inside a segment: it is the segment's end, an atomic access (`AtomicAt`) by a `mov` load.

- `step1In_at`: one instruction that the symbolic executor steps, falling through, is one confined step (`step1In`)
  within the environment's regions. `Step1.lean` has the same without the confinement.
- `atomicAt_load32`: a 32-bit `mov` load whose address the symbolic state names is an atomic access to that word.
- `SegEnd.load`: such a load ends a segment. It asks nothing of the word's value, and the word need not be in the
  claim's footprint. The word may be one on which a call is open.
- `addrOf_label`: a label takes no bytes.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Host]

/-- A label takes no bytes: the directive after it is at its address. -/
theorem addrOf_label {k : Nat} {l : Label} (hd : Host.prog[k]? = some (.label l)) :
    Host.addrOf (k + 1) = Host.addrOf k := by
  have hs : Host.layout.size k = 0 := by simp only [Kraken.Layout.size, hd]
  rw [Host.addrOf_succ hd, hs]
  exact Int64.add_zero _

/-- **An instruction of the program, run from its address, is one machine step** within `Rd` and `Wr`, if its semantics
is within them. -/
theorem step1Acc_of_interp {k : Nat} {i : Instr} {p : Program} (hdp : (.instr i :: p).IsInfixAt Host.prog k)
    {Rd Wr : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineData}
    (h : (Directive.interp (.instr i) s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' ↦ .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).AllAcc Rd Wr post) :
    step1Acc Rd Wr Host.exe ⟨s, Host.addrOf k⟩ post := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (instr_size_pos hd)).symm⟩
  unfold step1Acc Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd (by omega))]
  rw [hsucc, hsize] at h
  simp only [Directives.interp, hsize]
  exact h

/-- **A directive that the symbolic executor steps, falling through, is one confined machine step** to a state its
result describes, at the next directive. -/
theorem step1In_at {code : List Directive} {k : Nat} (hp : NativeRustcX64.Placed code k) {i : Nat} {env : Env}
    {S S' : SState} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m) (hs : stepAt code i S = some S')
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, env.Rd q → Rd q) (hWr : ∀ q, env.Wr q → Wr q) :
    step1In Host.exe Rd Wr ⟨m, Host.addrOf (k + i)⟩
      fun st ↦ Match env S' st.data ∧ st.pc = Host.addrOf (k + i + 1) := by
  unfold stepAt at hs
  split at hs
  · rename_i op hi
    split at hs
    · cases hs
      rename_i h
      have hdp : [Kraken.Directive.instr (.regular .W64 _ op)].IsInfixAt Host.prog (k + i) :=
        List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
          obtain rfl : j = 0 := by simpa using hj
          exact hp.1.getElem?_of hi rfl
      exact step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr (step1Acc_of_interp hdp
        (stepOp_ok op _ _ _ m ⟨Host.addrOf (k + i), Host.addrOf (k + i + 1)⟩ hwf hm h nofun)))
    · cases hs
  · cases hs

/-- **A 32-bit load is an atomic access to its word**: the instruction at `i` is `movl e, r`, and the symbolic state
gives `e` the address `a`. -/
theorem atomicAt_load32 {code : List Directive} {k : Nat} (hp : NativeRustcX64.Placed code k) {i : Nat}
    {r} {e : AddrExpr} (hi : code[i]? = some (.instr (.regular .W64 .W32 (.mov (.reg r) (.regOrMem (.mem e))))))
    {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {x : Sym} (hx : S.addr e = some x)
    {a : BitVec 64} (ha : x.eval env = a) : AtomicAt Host.exe [(a, 4)] ⟨m, Host.addrOf (k + i)⟩ := by
  have hd := hp.1.getElem?_of hi rfl
  exact ⟨k + i, .regular .W64 .W32 (.mov (.reg r) (.regOrMem (.mem e))), Host.layout.size (k + i),
    by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, rfl, _, List.mem_singleton.mpr rfl, rfl,
    (hm.addr hx _).trans ha⟩

/-- **A load of a shared word ends a segment**: the word is aligned, the claim may share it, and no other claim has it
in its write set. The step reads the word and what the claim may read, and writes only what the claim may write. -/
theorem SegEnd.load {rt : Runtime} {tb : BitVec 64} {on : Option OnceRun} {Rd Wr oR oW held Sh R W : BitVec 64 → Prop}
    {st : MachineState} {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop} {P : MachineState → Prop}
    {a : BitVec 64 × Nat} (hal : AlignedWords [a]) (hsh : ∀ q, InRange a.1 a.2 q → Sh q ∧ ¬ oW q)
    (hat : AtomicAt Host.exe [a] st) (hst : step1In Host.exe R W st P) (hR : ∀ q, R q → Rd q ∨ InRange a.1 a.2 q)
    (hW : ∀ q, W q → Wr q) (hG : ∀ s, P s → G (fun _ ↦ False) on s) :
    SegEnd Host.exe rt tb on Rd Wr oR oW held Sh st G :=
  .inr (.inl ⟨a, hal, hsh, hat, .inr (allIn_mono hR hW hG _ hst)⟩)

end

end

#guard_axioms step1In_at
#guard_axioms atomicAt_load32
#guard_axioms SegEnd.load

end ProverAsm.Runtime
