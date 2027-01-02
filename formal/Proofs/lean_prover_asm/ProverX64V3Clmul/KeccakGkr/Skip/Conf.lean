module

public import ProverAsm.Runtime.X64.ClaimConf
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.RegsIn

/-!
# Closure1's blocks in any run that says what a step may read and write (x86-64)

Closure1's claim runs sequentially and as a claim of the pool. Its blocks without an allocation are proved in any run whose steps read only `Rd` and write only `Wr`.

- `RegsA`: the regions of an environment are among those bytes, region by region; `envIn_regs` gives `EnvIn`. `RgIn`: the same of a layout's regions.
- `exec_atA`, `exec_atAF`: a block under the steps themselves; `exec_atC`, `exec_atCF`, `walk_thenC`: a block and a walk under a `Conf`.
- `MemsetC`: the call of `memset` under a `Conf`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

export ProverAsm.Runtime.X64 (Conf)

@[expose] public section

/-- The regions `l`, the first of index `k`: the bytes of each are in `Rd`, and it is read-only, or they are in `Wr`. -/
def RegsA (Rd Wr : BitVec 64 → Prop) (ro : List Nat) : Nat → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | k, y :: l => ((∀ i < y.2, Rd (y.1 + BitVec.ofNat 64 i)) ∧ (k ∈ ro ∨ ∀ i < y.2, Wr (y.1 + BitVec.ofNat 64 i))) ∧ RegsA Rd Wr ro (k + 1) l

/-- `memset` under the run `C`, from memory where the runtime `rt` lets a caller write its destination. -/
def MemsetC [Host] (C : Conf) (rt : Runtime) (S : Nat) : Prop :=
  NativeRustcX64.Sym.Cfg.SpecR C.tr (Kraken.label! "memset") (fun m ↦ (MemsetPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m) ∧ ∀ q, CopyMem S m q → C.Rd q ∧ C.Wr q)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

end

public section

variable {Rd Wr : BitVec 64 → Prop}

/-- An environment with no region. -/
theorem noRegs_in [Kraken.Labels] {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} : EnvIn Rd Wr (Env.ofMachine m [] vars ret) :=
  fun r b n hr ↦ by simp at hr

/-- The bytes of a region inside a range. -/
theorem wr_sub {a : BitVec 64} {n : Nat} (h : ∀ p, InRange a n p → Wr p) {o l : Nat} (hl : o + l ≤ n) (hn : n < 2 ^ 64) :
    ∀ i < l, Wr (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (ProverX64V3Clmul.Runtime.inRange_add hn (by omega))

theorem wr_all {a : BitVec 64} {n : Nat} (h : ∀ p, InRange a n p → Wr p) {l : Nat} (hl : l ≤ n) (hn : n < 2 ^ 64) :
    ∀ i < l, Wr (a + BitVec.ofNat 64 i) := fun i hi ↦ h _ (ProverX64V3Clmul.Runtime.inRange_add hn (by omega))

variable [Host] {C : Conf} {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop}

omit [Host] in
theorem regsA_get {ro : List Nat} : ∀ {l : List (BitVec 64 × Nat)} {k : Nat}, RegsA Rd Wr ro k l → ∀ {r : Nat} {b : BitVec 64} {n : Nat},
    l[r]? = some (b, n) → (∀ i < n, Rd (b + BitVec.ofNat 64 i)) ∧ (k + r ∈ ro ∨ ∀ i < n, Wr (b + BitVec.ofNat 64 i))
  | [], _, _, _, _, _, h => by simp at h
  | y :: l, k, h, 0, b, n, e => by
    obtain rfl : y = (b, n) := by simpa using e
    exact h.1
  | y :: l, k, h, r + 1, b, n, e => by
    have := regsA_get h.2 (r := r) (by simpa using e)
    rwa [show k + (r + 1) = k + 1 + r by omega]

omit [Host] in
theorem envIn_regs {env : Env} (h : RegsA Rd Wr env.roRegions 0 env.regions) : EnvIn Rd Wr env := fun r b n hr i hi ↦
  ⟨(regsA_get h hr).1 i hi, fun hro ↦ (regsA_get h hr).2.elim (fun h ↦ absurd (by simpa using h) hro) fun h ↦ h i hi⟩

omit [Host] in
/-- A part of a range. -/
theorem rng_sub {a p : BitVec 64} {n o l : Nat} (hl : o + l ≤ n) (hn : n < 2 ^ 64) (h : InRange (a + BitVec.ofNat 64 o) l p) : InRange a n p := by
  unfold InRange at h ⊢
  have e : p - a = (p - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by
    generalize BitVec.ofNat 64 o = x
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **A block in a run that reads only `Rd` and writes only `Wr`** (`exec_at_ro`). -/
theorem exec_atA (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) (hin : EnvIn Rd Wr env) (hpc : st.pc = Host.addrOf k)
    (hm : Match env S st.data) (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact Eventually.bindR (exec_soundAcc hk hx hwf hret hm (fun r b n hr i hi ↦ (hin r b n hr i hi).1) fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn)
    fun st' h ↦ cont st' h.1 h.2

/-- `exec_atA` where every region may be written (`exec_at`). -/
theorem exec_atAF (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WF)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) (hin : EnvIn Rd Wr env) (hpc : st.pc = Host.addrOf k)
    (hm : Match env S st.data) (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := exec_atA hk hx hwf.toWFRo hret hin hpc hm cont

/-- **A block under the run `C`** (`exec_at_ro`). -/
theorem exec_atC (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) (hin : EnvIn C.Rd C.Wr env) (hpc : st.pc = Host.addrOf k)
    (hm : Match env S st.data) (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually C.tr R st') :
    Eventually C.tr R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact Eventually.thenR C.lift (exec_soundAcc hk hx hwf hret hm (fun r b n hr i hi ↦ (hin r b n hr i hi).1) fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn)
    fun st' h ↦ cont st' h.1 h.2

/-- `exec_atC` where every region may be written (`exec_at`). -/
theorem exec_atCF (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WF)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) (hin : EnvIn C.Rd C.Wr env) (hpc : st.pc = Host.addrOf k)
    (hm : Match env S st.data) (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually C.tr R st') :
    Eventually C.tr R st := exec_atC hk hx hwf.toWFRo hret hin hpc hm cont

/-- **A walk under the run `C`** (`walk_then`). -/
theorem walk_thenC {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : NativeRustcX64.Placed code k) {i : Nat}
    {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo) (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) (hin : EnvIn C.Rd C.Wr env)
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually C.tr R st') lv) : Eventually C.tr R st :=
  walk_thenR C.lift hp hw hwf hret (fun r b n hr i hi ↦ (hin r b n hr i hi).1) (fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn) hpc hm cont

theorem memsetC_seq {rt : Runtime} {S : Nat} (h : MemsetSpec rt S) : MemsetC ProverAsm.Runtime.X64.Conf.all rt S := fun m hm ↦ h m hm.1

/-- `memset` is one step of a claim, whatever runtime its caller speaks of. -/
theorem memsetC_claim {rt rt' : Runtime} {S : Nat} (hS : rt.budget ≤ S) : MemsetC (ProverAsm.Runtime.X64.Conf.claim rt Rd Wr) rt' S := fun m ⟨⟨h1, h2, h3⟩, h4⟩ ↦
  ProverAsm.Runtime.X64.memsetR_claim hS m ⟨h1, h2, h3.call, fun q hq ↦ (h4 q (.inr hq)).1, fun q hq ↦ (h4 q hq).2⟩

end

end ProverX64V3Clmul.KeccakGkr.Skip
