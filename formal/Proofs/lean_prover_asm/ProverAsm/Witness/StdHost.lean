module

public import ProverAsm.Runtime.LibcWitness.Together
public import ProverAsm.Runtime.LibcWitness.SetupRun
public import ProverX64V3Clmul.Runtime.DispKit.LibDf
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy
import all ProverAsm.Contract.Runtime.PoolSetup
import all ProverAsm.Runtime.LibcWitness.Host
import all Bridge.Elf.X64.BinaryBridge
import all Elf.X64.Frame
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# A host with `std` in a function that no proof reads

`stdHost`: the witness host's program, then the function `std; cld; ret`, which is not pinned and has no label. No code of the
host calls it. So the host separates `LibDf` from `DfKept`; it is no example of a `bcmp` or a `memcpy` with `std` inside, and no
model of glibc.

- `Extends`: a host with more code after another host's, at other addresses and without labels. A run of the first is one of
  the second (`Extends.lift`).
- `stdHost_libDf`: it meets `LibDf`, the premise on the direction flag at the library's calls.
- `stdHost_not_dfKept`: it does not meet `DfKept`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

/-! ## A host with more code -/

/-- **`h'` is `h` with more code after it**, without labels and at addresses where `h` has no directive. Neither has a library beside its program, and they agree on the thread's base and on what a refusal proves. -/
def Extends (h h' : Host) : Prop :=
  ((∀ a, ¬ h.library.entry a) ∧ (∀ a, ¬ h'.library.entry a) ∧ h'.tp = h.tp ∧ h'.refuses = h.refuses) ∧ ∃ B, (@Host.exe h').withAddresses = (@Host.exe h).withAddresses ++ B ∧
    (∀ b ∈ B, ∀ l : Label, b.directive.isLabel l = false) ∧ ∀ a ∈ (@Host.exe h).withAddresses, ∀ b ∈ B, b.addr ≠ a.addr

section
variable {h h' : Host}

theorem Extends.labels (e : Extends h h') : @instLabelsOfHost h' = @instLabelsOfHost h := by
  obtain ⟨-, B, hB, hl, -⟩ := e
  simp only [instLabelsOfHost, Kraken.Executable.labels]
  congr 1
  funext l
  rw [hB, List.findSome?_append]
  refine (congrArg _ (List.findSome?_eq_none_iff.mpr fun b hb ↦ ?_)).trans Option.or_none
  simp [hl b hb l]

private theorem dropWhile_nil {p : Kraken.Addressable Directive → Bool} :
    ∀ {B : List (Kraken.Addressable Directive)}, (∀ b ∈ B, p b = true) → B.dropWhile p = []
  | [], _ => rfl
  | b :: B, h => by
    rw [List.dropWhile_cons, h b List.mem_cons_self]
    exact dropWhile_nil fun c hc ↦ h c (List.mem_cons_of_mem _ hc)

private theorem takeWhile_app {pc : Int64} {B : List (Kraken.Addressable Directive)} (hB : ∀ b ∈ B, b.addr ≠ pc) :
    ∀ A : List (Kraken.Addressable Directive), (A ++ B).takeWhile (·.addr = pc) = A.takeWhile (·.addr = pc)
  | [] => by
    cases B with
    | nil => rfl
    | cons b B => simp [hB b List.mem_cons_self]
  | a :: A => by simp only [List.cons_append, List.takeWhile_cons, takeWhile_app hB A]

private theorem dropWhile_app {pc : Int64} {B : List (Kraken.Addressable Directive)} (hB : ∀ b ∈ B, b.addr ≠ pc) :
    ∀ A : List (Kraken.Addressable Directive), ((A ++ B).dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc) =
      (A.dropWhile (·.addr ≠ pc)).takeWhile (·.addr = pc)
  | [] => by
    rw [List.nil_append, dropWhile_nil fun b hb ↦ decide_eq_true (hB b hb)]
    rfl
  | a :: A => by
    simp only [List.cons_append, List.dropWhile_cons]
    split
    · exact dropWhile_app hB A
    · exact takeWhile_app hB (a :: A)

/-- At each address the two hosts have the same directives, or `h` has none. -/
theorem Extends.directives (e : Extends h h') (pc : Int64) :
    (@Host.exe h').directivesAtAddress pc = (@Host.exe h).directivesAtAddress pc ∨
      (@Host.exe h).directivesAtAddress pc = [] := by
  obtain ⟨-, B, hB, -, hne⟩ := e
  simp only [Kraken.Executable.directivesAtAddress, hB]
  by_cases hp : ∀ b ∈ B, b.addr ≠ pc
  · exact .inl (congrArg _ (dropWhile_app hp _))
  · refine .inr ?_
    push Not at hp
    obtain ⟨b, hb, rfl⟩ := hp
    rw [dropWhile_nil fun a ha ↦ decide_eq_true (hne a ha b hb).symm]
    rfl

/-- **A run of `h` is a run of `h'`.** Where `h` has no directive its step stays, so the run needs no step there. -/
theorem Extends.lift (e : Extends h h') {Q : MachineState → Prop} {s : MachineState}
    (hr : Eventually (@NativeRustcX64.step1 h (@Host.exe h)) Q s) : Eventually (@NativeRustcX64.step1 h' (@Host.exe h')) Q s := by
  have hL := e.labels
  simp only [instLabelsOfHost] at hL
  obtain ⟨⟨hl, hl', htp, -⟩, -⟩ := id e
  induction hr with
  | done s hq => exact .done _ hq
  | step s mid hs _ ih =>
    by_cases hb : s.data.fsBase = h'.tp
    swap
    · exact .step _ mid (fun h ↦ absurd h hb) ih
    have hs := ((hs (hb.trans htp)).resolve_left fun h ↦ hl _ h.1).2
    unfold _root_.step1 Executable.step at hs
    dsimp only at hs
    rcases e.directives s.pc with hd | hd
    · refine .step _ mid (fun _ ↦ .inr ⟨hl' _, ?_⟩) ih
      unfold _root_.step1 Executable.step
      dsimp only
      rw [hL, hd]
      exact hs
    · rw [hd] at hs
      exact ih s hs

/-- **The premise on the library's calls passes to a host with more code**, where the setup of `TOPOLOGY` returns, and that of `POOL` ends only at the function for a failed allocation, which the host refused. -/
theorem Extends.libDf (e : Extends h h') {rt : Runtime} {S off : Nat} {tb : BitVec 64} (b : @BcmpSpecDf h S)
    (t : @Topo.TopologyInitDfIn h (fun _ ↦ False) rt S tb)
    (p : @PoolInitIn h (fun st ↦ st.pc = @Kraken.label! (@instLabelsOfHost h) handleAllocErrorLabel ∧ h.refuses) rt S tb off) : @LibDf h' rt S tb off := by
  unfold BcmpSpecDf at b
  unfold Topo.TopologyInitDfIn ProverAsm.Runtime.SpecOr at t
  unfold PoolInitIn ProverAsm.Runtime.PoolInitPre ProverAsm.Runtime.PoolInitPost ProverAsm.Runtime.PoolWrites at p
  rw [← e.labels] at b t p
  exact @LibDf.mk h' _ _ _ _ (fun m hm ↦ e.lift (b m hm)) (fun σ m hm ↦ (e.lift (t σ m hm)).mono fun _ hx ↦ hx.imp_right False.elim)
    fun σ T m hm ↦ (e.lift (p σ T m hm)).mono fun _ hx ↦ hx.imp_right fun ha ↦ @PoolInitEnd.alloc h' _ _ ⟨.inl ha.1, e.1.2.2.2.mpr ha.2⟩

end

/-! ## A program after a host's -/

theorem sizeBefore_le {e : Executable} {i j : Nat} (h : i ≤ j) : e.sizeBefore i ≤ e.sizeBefore j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Kraken.Executable.sizeBefore, List.take_add, List.map_append, List.sum_append]
  omega

/-- In a program of less than `2 ^ 64` bytes an address gives its offset. -/
theorem offset_of_addr {e : Executable} (hb : e.sizeBefore e.program.length < 2 ^ 64) {j k : Nat} (h : e.addrOf j = e.addrOf k) :
    e.sizeBefore j = e.sizeBefore k := by
  have hl : ∀ i, e.sizeBefore i < 2 ^ 64 := fun i ↦ by
    rcases Nat.le_total i e.program.length with hi | hi
    · exact Nat.lt_of_le_of_lt (sizeBefore_le hi) hb
    · have : e.sizeBefore i = e.sizeBefore e.program.length := by
        simp only [Kraken.Executable.sizeBefore, List.take_of_length_le hi, List.take_length]
      omega
  have h1 : Int64.ofNat (e.sizeBefore j) = Int64.ofNat (e.sizeBefore k) := (Int64.add_right_inj _).mp h
  have h2 : BitVec.ofNat 64 (e.sizeBefore j) = BitVec.ofNat 64 (e.sizeBefore k) := congrArg Int64.toBitVec h1
  have h3 := congrArg BitVec.toNat h2
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hl j), Nat.mod_eq_of_lt (hl k)] at h3

/-- The bytes of the program `p` at `h`'s sizes. -/
def bytesWith (h : Host) (p : Program) : Nat :=
  ((stripLayout h p).apply p).sizeBefore ((stripLayout h p).apply p).program.length

/-- **`h`'s program, then `q`**, at `h`'s sizes. -/
@[instance_reducible] def thenHost (h : Host) (q : Program) (hb : bytesWith h (h.prog ++ q) < 2 ^ 64) : Host where
  prog := h.prog ++ q
  tp := h.tp
  layout := stripLayout h (h.prog ++ q)
  library := .none _ _
  refuses := h.refuses
  secs := []
  secs_law := by simp
  addr_determines_offset _ _ e := offset_of_addr hb e

section
variable {h : Host} {q : Program} {hb : bytesWith h (h.prog ++ q) < 2 ^ 64}

private theorem then_get {i : Nat} (hi : i < h.prog.length) :
    (@Host.exe (thenHost h q hb)).program[i]? = (@Host.exe h).program[i]? := by
  have h1 : (h.prog ++ q)[i]? = h.prog[i]? := List.getElem?_append_left hi
  have h2 := @Kraken.Layout.apply_getElem? _ _ (h.prog ++ q) (stripLayout h (h.prog ++ q)) i
  have h3 := @Kraken.Layout.apply_getElem? _ _ h.prog h.layout i
  refine h2.trans (Eq.trans ?_ h3.symm)
  have hs : @Kraken.Layout.size _ _ (h.prog ++ q) (stripLayout h (h.prog ++ q)) i = @Kraken.Layout.size _ _ h.prog h.layout i := by
    unfold Kraken.Layout.size
    rw [h1]
    rfl
  rw [h1, hs]

private theorem then_before {i : Nat} (hi : i ≤ h.prog.length) :
    (@Host.exe (thenHost h q hb)).sizeBefore i = (@Host.exe h).sizeBefore i := by
  simp only [Kraken.Executable.sizeBefore]
  congr 2
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_take]
  split
  · exact then_get (by omega)
  · rfl

private theorem then_addr {i : Nat} (hi : i ≤ h.prog.length) :
    (@Host.exe (thenHost h q hb)).addrOf i = (@Host.exe h).addrOf i := by
  simp only [Kraken.Executable.addrOf, then_before hi]
  rfl

/-- **It is `h` with more code**, where `h` has no library, `q` has no label and `h`'s last directive has bytes. -/
theorem extends_then (hlib : ∀ a, ¬ h.library.entry a) (hq : ∀ d ∈ q, ∀ l : Label, d.isLabel l = false)
    (hl : (@Host.exe h).sizeBefore (h.prog.length - 1) < (@Host.exe h).sizeBefore h.prog.length) : Extends h (thenHost h q hb) := by
  have hn : (@Host.exe h).program.length = h.prog.length := by
    show ((h.layout.apply h.prog).program).length = _
    simp [Kraken.Layout.apply]
  have hA : (@Host.exe (thenHost h q hb)).withAddresses.take h.prog.length = (@Host.exe h).withAddresses := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, Kraken.Executable.getElem?_withAddresses_eq, Kraken.Executable.getElem?_withAddresses_eq]
    split
    · rename_i hi
      rw [then_get hi, then_addr (Nat.le_of_lt hi)]
    · rw [List.getElem?_eq_none (by omega)]
      rfl
  have hget : ∀ b ∈ (@Host.exe (thenHost h q hb)).withAddresses.drop h.prog.length, ∃ j, h.prog.length ≤ j ∧
      b.addr = (@Host.exe (thenHost h q hb)).addrOf j ∧ b.directive ∈ q := by
    intro b hb'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb'
    rw [List.getElem?_drop, Kraken.Executable.getElem?_withAddresses_eq] at hi
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hi
    refine ⟨_, Nat.le_add_right _ i, rfl, ?_⟩
    have h2 := (@Kraken.Layout.apply_getElem? _ _ (h.prog ++ q) (stripLayout h (h.prog ++ q)) (h.prog.length + i)).symm.trans hc
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h2
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hd
    exact List.mem_of_getElem? hd
  refine ⟨⟨hlib, fun _ h ↦ h, rfl, rfl⟩, (@Host.exe (thenHost h q hb)).withAddresses.drop h.prog.length, ?_, fun b hb' l ↦ ?_, fun a ha b hb' he ↦ ?_⟩
  · rw [← hA, List.take_append_drop]
  · obtain ⟨-, -, -, hd⟩ := hget b hb'
    exact hq _ hd l
  · obtain ⟨j, hj, hbj, -⟩ := hget b hb'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    rw [Kraken.Executable.getElem?_withAddresses_eq] at hi
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hin : i < h.prog.length := hn ▸ (List.getElem?_eq_some_iff.mp hc).1
    have h1 := offset_of_addr (e := @Host.exe (thenHost h q hb)) hb
      (hbj.symm.trans (he.trans (then_addr (q := q) (hb := hb) (Nat.le_of_lt hin)).symm))
    have h2 := sizeBefore_le (e := @Host.exe (thenHost h q hb)) hj
    have h3 := sizeBefore_le (e := @Host.exe h) (show i ≤ h.prog.length - 1 by omega)
    rw [then_before (Nat.le_refl _)] at h2
    rw [then_before (Nat.le_of_lt hin)] at h1
    omega

end

/-! ## The host -/

/-- A function that sets the direction flag and clears it before it returns. -/
def stdFn : Program := [.instr (.regular .W64 .W64 .std), .instr (.regular .W64 .W64 .cld), .instr retI]

theorem stdFn_bytes : bytesWith host (host.prog ++ stdFn) < 2 ^ 64 := by decide +kernel

/-- **The host with `std`**: the witness host's program, then `stdFn`. -/
@[instance_reducible] def stdHost : Host := thenHost host stdFn stdFn_bytes

/-- **It is the witness host with more code.** -/
theorem stdHost_extends : Extends host stdHost := by
  refine extends_then host_noLib (fun d hd l ↦ ?_) (by decide +kernel)
  simp only [stdFn, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> rfl

attribute [local instance] host in
/-- **It meets the premise on the library's calls**, for each runtime stack. -/
theorem stdHost_libDf {B S : Nat} {tb : BitVec 64} : @LibDf stdHost (wrt B) S tb 0 := by
  obtain ⟨_, hp⟩ := host_libc
  exact stdHost_extends.libDf (.of_kept host_dfKept (bcmp_spec hp)) (.of_in host_dfKept (topologyInit_returns hp)) fun σ T m hm ↦
    (Eventually.dfKept host_dfKept (poolInit_alloc hp σ T m hm)).mono fun _ h ↦ h.1.imp (fun h1 ↦ ⟨h1.1, h1.2.1, h1.2.2, h.2.trans hm.df⟩) fun h1 ↦ ⟨h1, host_refuses⟩

/-! ## `DfKept` fails -/

/-- A step at `std` sets the flag. -/
theorem step_std [Host] {k : Nat} {p : Program}
    (hp : (.instr (.regular .W64 .W64 .std) :: p : List Directive).IsInfixAt Host.prog k) (m : MachineData) :
    ∃ r, Executable.step Host.exe ⟨m, Host.addrOf k⟩ Kraken.Effects.done =
      .require_exec_access r fun _ ↦ .done ⟨{ m with df := true }, Host.addrOf (k + 1)⟩ := by
  have hd := hp.cons.1
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Sym.instr_size_pos hd)).symm⟩
  unfold Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd (by omega))]
  rw [hsucc, hsize]
  simp only [Directives.interp]
  unfold Directive.interp Instr.interp
  exact ⟨_, rfl⟩

/-- **A host that has one `std`, and no library, does not meet `DfKept`.** -/
theorem not_dfKept_of_std [Host] {k : Nat} {p : Program} (hl : ∀ a, ¬ Host.library.entry a)
    (hp : (.instr (.regular .W64 .W64 .std) :: p : List Directive).IsInfixAt Host.prog k) : ¬ DfKept := fun hd ↦ by
  obtain ⟨r, h⟩ := step_std hp { SetupRun.mS with df := false, fsBase := Host.tp }
  have h2 := hd ⟨{ SetupRun.mS with df := false, fsBase := Host.tp }, Host.addrOf k⟩ (fun _ ↦ True)
    (fun _ ↦ .inr ⟨hl _, by unfold _root_.step1; rw [h]; trivial⟩) rfl
  have h2 := (h2.resolve_left fun h ↦ hl _ h.1).2
  unfold _root_.step1 at h2
  rw [h] at h2
  exact Bool.noConfusion (show true = false from h2.2)

theorem stdHost_not_dfKept : ¬ @DfKept stdHost := by
  refine @not_dfKept_of_std stdHost host.prog.length stdFn.tail (fun _ h ↦ h) ⟨[], ?_⟩
  rw [List.append_nil]
  exact (List.drop_left (l₁ := host.prog) (l₂ := stdFn)).symm

end

#guard_axioms Extends.lift
#guard_axioms stdHost_libDf
#guard_axioms stdHost_not_dfKept

end ProverAsm.Runtime.LibcWitness
