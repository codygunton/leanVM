module

public import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
public import ProverAsm.Runtime.LibcWitness.Pinned.Host
public import ProverAsm.Runtime.X64.EnvLookup.Closure
public import ProverAsm.Runtime.X64.PoolInit.External
public import ProverAsm.Runtime.X64.PoolInit.TurnId
public meta import Kraken.X64.Parser
import ProverAsm.Heavy

/-!
# Stand-ins for the C library's functions that `POOL`'s setup calls

`retConst l i` is a function at the label `l` that loads a constant into RAX and returns:

- `pthread_attr_init` returns the error number `12`: **it refuses, always**;
- `sysconf` returns `4096`, `dlsym` and `__pthread_get_minstack` return `0`;
- `getenv` is the witness's own, which returns null for each name.

`refusedAttrs` is the model of the attributes: none are ever initialized. `spawnLibc_refused`: with it the stand-ins meet
all of `SpawnLibc`. The contracts of `pthread_attr_setstacksize`, `pthread_attr_destroy` and `pthread_detach` ask for
initialized attributes or a joinable handle, so here they are EMPTY and need no code.

`idExhausted_stops`: the function that reports used up thread ids has a stand-in that jumps to `abort` (`stopAt`). Its
pinned text is not in the package.

**These are not the functions of an installed C library**, and nothing here says a word about one.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime ProverAsm.Runtime.Spawn
open Kraken.X64.Parser

@[expose] public section

/-- The error number `ENOMEM`. -/
def movErr : List Directive := ⸨prog|
  movl $12, %eax ⸩

/-- The size of a page. -/
def movPage : List Directive := ⸨prog|
  movl $4096, %eax ⸩

/-- Null, or a size of zero. -/
def movNull : List Directive := ⸨prog|
  xorl %eax, %eax ⸩

/-- **The function at `l` that runs `i` and returns.** -/
def retConst (l : Label) (i : List Directive) : List Directive := (.label l :: i) ++ gv1

/-- `i` puts `v` into RAX and keeps the memory, RSP and the callee-saved registers. -/
def Loads (i : List Directive) (v : BitVec 64) : Prop :=
  ∀ l : Label, ∃ S' x, exec (.label l :: i) (init []) = some (S', .fall) ∧ S'.mem = [] ∧ S'.reg .rsp = some (.reg .rsp) ∧
    keeps (init []) S' = true ∧ S'.reg .rax = some x ∧ ∀ (L : Kraken.Labels) (env : Env), @Sym.eval L env x = v

/-- **The attributes of a library that refuses each of them**: none are initialized, and no handle is joinable. -/
def refusedAttrs : Attrs where
  Init _ _ := False
  Size _ _ _ := False
  init_of_size _ _ _ := id
  init_frame _ _ _ h _ := h
  size_frame _ _ _ _ h _ := h
  Joinable _ _ _ := False
  join_frame _ _ _ _ h _ := h

/-- **The host places the stand-ins** of `POOL`'s setup. -/
structure PoolStubs [Host] : Prop where
  attrInit : ∃ k, NativeRustcX64.Placed (retConst "pthread_attr_init" movErr) k
  sysconf : ∃ k, NativeRustcX64.Placed (retConst "sysconf" movPage) k
  dlsym : ∃ k, NativeRustcX64.Placed (retConst "dlsym" movNull) k
  minStack : ∃ k, NativeRustcX64.Placed (retConst minStackFnLabel movNull) k
  getenv : ∃ k, NativeRustcX64.Placed getenvCode k
  exhausted : ∃ k, NativeRustcX64.Placed (stopAt X64.PoolInit.idExhaustedLabel) k

end

public section

theorem loads12 : Loads movErr 12#64 := fun _ ↦ ⟨_, _, rfl, rfl, rfl, by decide, rfl, fun _ _ ↦ rfl⟩
theorem loads4096 : Loads movPage 4096#64 := fun _ ↦ ⟨_, _, rfl, rfl, rfl, by decide, rfl, fun _ _ ↦ rfl⟩
theorem loads0 : Loads movNull 0#64 := fun _ ↦ ⟨_, _, rfl, rfl, rfl, by decide, rfl, fun _ _ ↦ rfl⟩

/-- The witness's `getenv` is one of these functions. -/
theorem getenvCode_eq : getenvCode = retConst "getenv" movNull := rfl

/-- The last block. -/
theorem ret_block : ∃ S', exec gv1 sRet = some (S', .ret (.load 0 0 8)) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rax = some (.reg .rax) ∧ S'.mem = [] ∧ keeps sRet S' = true := ⟨_, rfl, rfl, rfl, rfl, by decide⟩

section
variable {l : Label} {i : List Directive} {v : BitVec 64} {P : MachineData → Prop}

/-- The function returns `v` and changes no memory, on a host whose steps keep the direction flag. -/
theorem retConst_run [Host] {k : Nat} (hp : NativeRustcX64.Placed (retConst l i) k) (hdf : DfKept) (hi : Loads i v)
    (hP : ∀ m, P m → StackOk m 0 ∧ m.df = false) :
    Spec (Kraken.label! l) P (fun m m' ↦ (Saved m m' ∧ m'.dmem = m.dmem ∧ reg m' .rax = v) ∧ m'.df = false) := by
  refine spec_df' hdf (Q := fun m m' ↦ Saved m m' ∧ m'.dmem = m.dmem ∧ reg m' .rax = v) (fun m h ↦ (hP m h).2) fun m h ↦ ?_
  obtain ⟨S', x, e0, em, es, ek, ea, ev⟩ := hi l
  obtain ⟨S'', e1, e2, e3, e4, e5⟩ := ret_block
  rw [show Kraken.label! l = Host.addrOf k from hp.label (j := 0) rfl]
  refine exec_at (st := ⟨m, Host.addrOf k⟩) hp.1.append.1 e0 (Env.wf_nil _) (fun _ h ↦ nomatch h) rfl (match_nil _)
    fun st1 hm1 hpc1 ↦ ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) em
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl ek
  have hr1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl es
  have ha1 : reg st1.data .rax = v := (hm1.regs .rax _ ea).trans (ev _ _)
  exact (ret_then hp.1.append.2 e1 e2 e3 e4 e5 hpc1 (hP m h).1 hr1 fun _ _ ↦ by rw [hd1]).mono
    fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, hs1.trans h5, h3.trans hd1, h4.trans ha1⟩

/-- **The function returns `v` and changes no memory**, on each host that places it. -/
theorem retConst_spec [h : Host] {k : Nat} (hp : NativeRustcX64.Placed (retConst l i) k)
    (hno : (retConst l i).all noZmmsDf = true) (hi : Loads i v) (hP : ∀ m, P m → StackOk m 0 ∧ m.df = false) :
    Spec (Kraken.label! l) P (fun m m' ↦ (Saved m m' ∧ m'.dmem = m.dmem ∧ reg m' .rax = v) ∧ m'.df = false) := by
  have hL : @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h := stripZmmsDfHost_labels h
  have e := @retConst_run l i v P (stripZmmsDfHost h) _ (hp.toStripZmmsDf hno) (dfKept_stripZmmsDf h) hi hP
  rw [hL] at e
  exact spec_of_strip e

end

variable [Host] {rt : Runtime} {S : Nat}

omit [Host] in
/-- A return with the memory as it was. -/
theorem libRet_same [Kraken.Labels] {σ : RtState} {m m' : MachineData} (hpre : RtPre rt S σ m) (hs : Saved m m')
    (hd : m'.dmem = m.dmem) (hdf : m'.df = false) (G : BitVec 64 → Prop) : LibRet rt S σ σ G m m' :=
  ⟨rtPost_same hpre hs hd G, fun _ h ↦ .inl h, rfl, holeKept_of_eq hd, hdf⟩

/-- A call's stack and direction flag. -/
theorem libPre_ok {σ : RtState} {m : MachineData} (h : LibPre rt S σ m) : StackOk m 0 ∧ m.df = false :=
  ⟨stackOk_zero h.1.1, h.2.1⟩

/-- **The stand-ins meet the contracts of `SpawnLibc`**, for each runtime and each stack, with attributes that are always refused. -/
theorem spawnLibc_refused (hp : PoolStubs) : SpawnLibc rt refusedAttrs S := by
  obtain ⟨⟨_, ha⟩, ⟨_, hs⟩, ⟨_, hd⟩, ⟨_, hm⟩, -, -⟩ := hp
  exact {
    attrInit := fun σ m h ↦ (retConst_spec (P := AttrPre rt S σ) ha rfl loads12 (fun _ h ↦ libPre_ok h.1) m h).mono
      fun _ ⟨h1, h2, ⟨hs, hd, hr⟩, hf⟩ ↦ ⟨h1, h2, ⟨σ, libRet_same h.1.1 hs hd hf _⟩, fun h0 ↦ by
        rw [hr] at h0
        exact absurd h0 (by decide)⟩
    attrStack := fun _ _ h ↦ False.elim h.2
    attrDestroy := fun _ _ h ↦ False.elim h.2
    detach := fun _ _ h ↦ False.elim h.2
    sysconf := fun σ m h ↦ (retConst_spec (P := LibPre rt S σ) hs rfl loads4096 (fun _ h ↦ libPre_ok h) m h.1).mono
      fun _ ⟨h1, h2, ⟨hs, hd, hr⟩, hf⟩ ↦ ⟨h1, h2, ⟨σ, libRet_same h.1.1 hs hd hf _⟩, 12, by decide, by
        rw [hr]
        decide⟩
    dlsym := fun σ m h ↦ (retConst_spec (P := LibPre rt S σ) hd rfl loads0 (fun _ h ↦ libPre_ok h) m h.1).mono
      fun _ ⟨h1, h2, ⟨hs, hd, hr⟩, hf⟩ ↦ ⟨h1, h2, ⟨σ, libRet_same h.1.1 hs hd hf _⟩, .inl hr⟩
    minStack := fun _ σ m h ↦ (retConst_spec (P := LibPre rt S σ) hm rfl loads0 (fun _ h ↦ libPre_ok h) m h).mono
      fun _ ⟨h1, h2, ⟨hs, hd, hr⟩, hf⟩ ↦ ⟨h1, h2, ⟨σ, libRet_same h.1 hs hd hf _⟩, by
        rw [hr]
        decide⟩ }

/-- **The witness's `getenv` finds no variable**, whatever the name. -/
theorem getenv_unset {k : Nat} (hp : NativeRustcX64.Placed getenvCode k) (ks : List UInt8) :
    X64.EnvLookup.Closure.GetenvUnsetSpec ks rt S := fun σ m h ↦
  (retConst_spec (P := fun m ↦ RtPre rt S σ m ∧ m.df = false) (getenvCode_eq ▸ hp) rfl loads0
    (fun _ h ↦ ⟨stackOk_zero h.1.1, h.2⟩) m ⟨h.1, h.2.1⟩).mono
    fun _ ⟨h1, h2, ⟨hs, hd, hr⟩, hf⟩ ↦ ⟨h1, h2, ⟨σ, rtPost_same h.1 hs hd _, rfl, holeKept_of_eq hd⟩, hf, hr⟩

/-- **The stand-in for the function that reports used up thread ids stops.** -/
theorem idExhausted_stops {k : Nat} (hp : NativeRustcX64.Placed (stopAt X64.PoolInit.idExhaustedLabel) k) :
    X64.PoolInit.IdExhaustedStops AtStop := by
  rintro ⟨m, pc⟩ hpc - - -
  obtain rfl : pc = Kraken.label! X64.PoolInit.idExhaustedLabel := hpc
  exact (stopAt_spec hp (P := fun _ ↦ True) (Q := fun _ _ ↦ False) m trivial).mono
    fun _ h ↦ h.elim (fun h ↦ h.2.2.elim) id

end

#guard_axioms spawnLibc_refused
#guard_axioms getenv_unset
#guard_axioms idExhausted_stops

end ProverAsm.Runtime.LibcWitness
