module

public import ProverX64V3Clmul.Runtime.Threads.Start.WalkPc

/-!
# A walk's steps, each at a place of the program (threads)

The image places the C library's code as well as the program's. A step of the thread model at a place of the
library is a call of the library (`LibCalls`), never an instruction of the image, so a lemma that turns a walk into
the model's steps needs each step at a place of the program. The premise on the library is then that its places are
off the program's placed code (`LibOffProg`), no longer that they hold no directive.

- `ProgPc`, `LibOffProg`, `LibOffProg.not_lib`: a place of the program, and the library off them;
- `step1AccP`: a step within `Rd` and `Wr` from a place of the program;
- `walk_thenP`: `walk_thenAcc` with each step at a place of the program (`Start.walk_okPc`, the directive one of the
  walked code's).
-/

namespace ProverAsm.Threads

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

section
variable [Host]

/-- **A place of the program**: the address of a directive of some code placed in the image. -/
def ProgPc (pc : Int64) : Prop :=
  ∃ (c : List Directive) (k j : Nat), Placed c k ∧ j < c.length ∧ pc = Host.addrOf (k + j)

/-- **The C library's places are off the program's code**: no directive of a placed code is at a place of the
library (`lib`, the C library's mapped code, is apart from the program's segments). -/
def LibOffProg (lib : Int64 → Prop) : Prop :=
  ∀ (c : List Directive) (k j : Nat), Placed c k → j < c.length → ¬ lib (Host.addrOf (k + j))

/-- **No instruction of placed code is at a place of the C library**: the library's own sections are placed code too,
and hold a place of the library (an entry's label), so only the instructions are kept off (`LibOffProg` is false beside
`lib (label! "syscall")`). It follows from the library's text (`Start.libOffInstr_of`, `TextOk.off`). -/
def LibOffInstr (lib : Int64 → Prop) : Prop :=
  ∀ (c : List Directive) (k j : Nat) (i : Instr), Placed c k → c[j]? = some (.instr i) → ¬ lib (Host.addrOf (k + j))

theorem progPc_of {code : List Directive} {k j : Nat} (hp : Placed code k) (hj : j < code.length) :
    ProgPc (Host.addrOf (k + j)) :=
  ⟨code, k, j, hp, hj, rfl⟩

/-- `LibOffProg` asks more than `LibOffInstr`. -/
theorem LibOffProg.instr {lib : Int64 → Prop} (h : LibOffProg lib) : LibOffInstr lib :=
  fun c k j _ hp hj ↦ h c k j hp (List.getElem?_eq_some_iff.mp hj).1

theorem LibOffProg.not_lib {lib : Int64 → Prop} (h : LibOffProg lib) {pc : Int64} (hp : ProgPc pc) : ¬ lib pc := by
  obtain ⟨c, k, j, hc, hj, rfl⟩ := hp
  exact h c k j hc hj

/-- **One step within `Rd` and `Wr` from a place of the program.** -/
def step1AccP (Rd Wr : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  step1Acc Rd Wr Host.exe s P ∧ ProgPc s.pc

/-- A run of steps from places of the program is one of steps off the library's places. -/
theorem Eventually.offLib {lib : Int64 → Prop} (hl : LibOffProg lib) {Rd Wr : BitVec 64 → Prop}
    {Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1AccP Rd Wr) Q s) :
    Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ ¬ lib s.pc) Q s :=
  Eventually.of_imp (fun _ _ h ↦ ⟨h.1, hl.not_lib h.2⟩) h

end

section
variable [Host] {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **`walk_thenAcc`, each step at a directive of the walked code** (`Start.walk_okPc`). -/
theorem walk_thenP {Rd Wr : BitVec 64 → Prop} (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1AccP Rd Wr) R st') lv) :
    Eventually (step1AccP Rd Wr) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  have h := Start.walk_okPc (jt := jt) (C := fun _ ↦ True) hp (fun _ _ ↦ trivial) hwf _ [] i _ S lv hw
    (dropN_eq i code).symm trivial (fun _ h => mem_of_allOf hret h) trivial d hm
  refine eventually_trans _ _ _ _ (Eventually.of_imp (fun _ _ ⟨h1, a, h2, _, j, h4, _, h6⟩ =>
      ⟨Kraken.Effects.AllAcc.mono (Env.rd_sub hRd) (Env.wr_sub hWr) h1, code, k, j, hp, h6, h4 ▸ h2⟩) h)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

end

end

end ProverAsm.Threads
