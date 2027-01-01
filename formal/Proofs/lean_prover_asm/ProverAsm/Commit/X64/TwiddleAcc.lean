module

public import Elf.X64.Sym.Cfg.Acc
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The bytes that `AdditiveNttF64::twiddle` uses (x86-64)

`TwIn`: the bytes that a call of `twiddle` reads and writes, for a step relation `tr`. A step that reads only `Rd`
and writes only `Wr` is a step of `tr`. The stack is in both. `Rd` has the table and the constant pools too.

`exec_atR`, `exec_nilR` and `exec_roR` run one block under `tr`: with any regions, with none, and with one that the
block only reads.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit.X64 ProverAsm.Runtime

public section

section
variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

/-- **The bytes that `twiddle` uses**, from its entry `m`, with the table's buffers at `ev` and `tb`. -/
structure TwIn (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) (m : MachineData)
    (dim : Nat) (ev tb : BitVec 64) : Prop where
  lift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s
  stack : ∀ q, InRange (rspOf m - BitVec.ofNat 64 24) 32 q → Rd q ∧ Wr q
  table : ∀ r ∈ nttRegions (reg m .rdi) ev tb dim, ∀ q, InRange r.1 r.2 q → Rd q
  pools : ∀ t ∈ twiddleTables, ∀ q, InRange (Kraken.label! t.1).toBitVec t.2.length q → Rd q

/-- The evaluations are bytes that `twiddle` reads. -/
theorem TwIn.evals {m : MachineData} {dim : Nat} {ev tb : BitVec 64} (C : TwIn tr Rd Wr m dim ev tb) :
    ∀ q, InRange ev (8 * (Statement.Commit.nttEvals dim).length) q → Rd q :=
  C.table (ev, 8 * (Statement.Commit.nttEvals dim).length) (by simp [nttRegions])

/-- Each run may use all bytes under `step1`. -/
theorem TwIn.all {m : MachineData} {dim : Nat} {ev tb : BitVec 64} :
    TwIn (step1 Host.exe) (fun _ => True) (fun _ => True) m dim ev tb where
  lift _ _ h := Kraken.Effects.AllAcc.step1 h
  stack _ _ := ⟨trivial, trivial⟩
  table _ _ _ _ := trivial
  pools _ _ _ _ := trivial

/-- **A block under any step relation `tr`** that has every step within `Rd` and `Wr`, from a machine state at the
block's address. -/
theorem exec_atR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) {env : Env} {ds : List Directive} {k : Nat}
    {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hlift (exec_soundAcc hk hx hwf hret hm hRd hWr) fun st h => cont st h.1 h.2

/-- `exec_atR` for a block that uses no memory. -/
theorem exec_nilR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) {m : MachineData} {ds : List Directive}
    {k : Nat} {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hret : ∀ l, x = .call l → (Env.ofMachine m []).ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match (Env.ofMachine m []) S st.data)
    (cont : ∀ st', Match (Env.ofMachine m []) S' st'.data →
      PcOk (Env.ofMachine m []) x (Host.addrOf (k + ds.length)) st' → Eventually tr R st') :
    Eventually tr R st :=
  exec_atR hlift hk hx (Env.wf_nil m).toWFRo hret hpc hm
    (fun r b n h => by rw [show (Env.ofMachine m []).regions = [] from rfl, List.getElem?_nil] at h; cases h)
    (fun r b n h => by rw [show (Env.ofMachine m []).regions = [] from rfl, List.getElem?_nil] at h; cases h) cont

/-- `exec_atR` for a block with one region, that it only reads. -/
theorem exec_roR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s) {env : Env} {p : BitVec 64} {n : Nat}
    (hrs : env.regions = [(p, n)]) (hro : env.roRegions = [0]) (hR : ∀ i < n, Rd (p + BitVec.ofNat 64 i))
    {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WF)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually tr R st') :
    Eventually tr R st :=
  exec_atR hlift hk hx hwf.toWFRo hret hpc hm
    (fun r b m h i hi => by
      rw [hrs] at h
      match r, h with
      | 0, h => cases h; exact hR i hi
      | _ + 1, h => cases h)
    (fun r b m h => by
      rw [hrs] at h
      match r, h with
      | 0, _ => exact fun hr => absurd (by rw [hro]; exact List.mem_cons_self) hr
      | _ + 1, h => cases h)
    cont

end

end

end ProverAsm.Commit.X64
