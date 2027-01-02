module

public import ProverAsm.Runtime.X64.ClaimConf
public import ProverAsm.Contract.Commit.Room

/-!
# A function's walks with the bytes that it writes

A function's proof by cuts says at each cut which regions are read-only, so the same certificates bound what it writes. `WConf` is a step relation (`Conf`) that takes
steps reading any byte and writing only `Wr`: the program's own run (`WConf.seq`), and a claim's segment that writes only `Wr` (`WConf.claim`). One proof of a
function for every `WConf` gives its sequential contract and its walk in a claim. What the claim reads comes from its memory: a run on the memory of the claim's own
bytes reads no other (`confine_reads`).

- `WIn C W`: the bytes `W` are among those that the run `C` may write. A function's theorems take it for the function's stack and outputs.
- `SpecW C entry P Q W`: a contract under `C` of a function that writes `W m`. `SpecW.spec`: the sequential contract.
- `At2.walkWr`, `walk_thenW`, `walk_casesW`, `exec_atW`: a walk or a block whose writable regions are among `C.Wr`. `Cut.WIn` says it of a cut; `wrIn` checks that the
  cut's writable regions are in a list, by their ghosts.
- `MemcpyW`, `MemsetW`: the calls.
-/

namespace ProverAsm.Runtime.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

/-- **A step relation that bounds the writes alone.** -/
structure WConf [Host] extends Conf where
  rdAll : ∀ q, Rd q

/-- **The bytes `W` are among those that the run `C` may write.** -/
class WIn [Host] (C : WConf) (W : BitVec 64 → Prop) : Prop where
  sub : ∀ q, W q → C.Wr q

/-- What a function entered at `m` writes, with `S` bytes of stack: its stack with the return address, and the regions `outs`. -/
def TaskW (S : Nat) (outs : List (BitVec 64 × Nat)) (m : MachineData) (q : BitVec 64) : Prop := scratchRet m S q ∨ InRegions outs q

/-- The writable regions of the cut `c` are within `Wr`. -/
def _root_.NativeRustcX64.Sym.Cfg.Cut.WIn (Wr : BitVec 64 → Prop) (c : Cut) (g : Nat → BitVec 64) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → r ∉ c.ro → ∀ i < n, Wr (b + BitVec.ofNat 64 i)

/-- The writable regions of the environment `env` are within `Wr`. -/
def _root_.NativeRustcX64.Sym.Env.WIn (Wr : BitVec 64 → Prop) (env : Env) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i)

/-- Each writable region of `c` is one of `l`, its base a ghost. -/
def wrIn (c : Cut) (l : List (Nat × Nat)) : Bool := c.rs.zipIdx.all fun p ↦ c.ro.contains p.2 || l.contains p.1

section
variable [Host]

/-- The program's own run. -/
def WConf.seq : WConf := { Conf.all with rdAll := fun _ ↦ trivial }

/-- **A claim's segment that writes only `Wr`.** -/
def WConf.claim (rt : Runtime) (Wr : BitVec 64 → Prop) : WConf := { Conf.claim rt (fun _ ↦ True) Wr with rdAll := fun _ ↦ trivial }

/-- **A contract under the run `C`** of a function that writes only `W m`. -/
def SpecW (C : WConf) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) (W : MachineData → BitVec 64 → Prop) : Prop :=
  SpecR C.tr entry (fun m ↦ P m ∧ ∀ q, W m q → C.Wr q) Q

/-- `SpecW` for a function that may stop in `Stp` (`SpecVia`). -/
def SpecViaW (C : WConf) (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop)
    (W : MachineData → BitVec 64 → Prop) : Prop :=
  ∀ m, P m → (∀ q, W m q → C.Wr q) → Eventually C.tr (fun s ↦ (s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) ∨ Stp s) ⟨m, entry⟩

/-- `memcpy`, which writes its destination and its stack. -/
def MemcpyW (C : WConf) (rt : Runtime) (S : Nat) : Prop :=
  SpecW C (Kraken.label! "memcpy") (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m) (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)
    (CopyMem S)

/-- `memset`. -/
def MemsetW (C : WConf) (rt : Runtime) (S : Nat) : Prop :=
  SpecW C (Kraken.label! "memset") (fun m ↦ MemsetPre m ∧ StackOk m S ∧ DataRule rt (CopyMem S m) m) (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)
    (CopyMem S)

end

end

public section

/-- The cut's check, with the bytes of `l` in `Wr`. -/
theorem wIn_of {Wr : BitVec 64 → Prop} {c : Cut} {l : List (Nat × Nat)} (h : wrIn c l = true) {g : Nat → BitVec 64}
    (hl : ∀ p ∈ l, ∀ i < p.2, Wr (g p.1 + BitVec.ofNat 64 i)) : c.WIn Wr g := by
  intro r b n hr hro i hi
  rw [Cut.regions_get] at hr
  obtain ⟨⟨j, n'⟩, hp, e⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have := List.all_eq_true.mp h ((j, n'), r) (List.mem_zipIdx_iff_getElem?.mpr hp)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
  exact hl _ (this.resolve_left hro) i hi

variable [Host] {C : WConf} {k : Nat} {m0 : MachineData} {fsz : Nat} {rel : Option (BitVec 64 → Prop)}

instance (W : BitVec 64 → Prop) : WIn .seq W := ⟨fun _ _ ↦ trivial⟩

/-- The last `n` bytes of a function's stack, with the return address. -/
theorem wIn_stack {S n : Nat} {outs : List (BitVec 64 × Nat)} [h : WIn C (TaskW S outs m0)] (hS : n ≤ S) :
    ∀ i < n + 8, C.Wr (rspOf m0 - BitVec.ofNat 64 n + BitVec.ofNat 64 i) := fun i hi ↦ h.sub _ (.inl (by
  have e2 : rspOf m0 - BitVec.ofNat 64 n + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - n + i) := by
    rw [show S = (S - n) + n by omega, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (S - n) = a, BitVec.ofNat 64 n = b, BitVec.ofNat 64 i = c
    bv_omega
  rw [e2]
  exact inRange_base_add (by omega)))

/-- The bytes of a function's frame, `fsz` bytes below its entry, with the return address. -/
theorem wIn_frame {S : Nat} {outs : List (BitVec 64 × Nat)} [h : WIn C (TaskW S outs m0)] {g : Nat → BitVec 64} (hf : Fixed m0 fsz g) (hS : fsz ≤ S) :
    ∀ i < fsz + 8, C.Wr (g 17 + BitVec.ofNat 64 i) := by
  rw [show g 17 = rspOf m0 - BitVec.ofNat 64 fsz by rw [← hf.base, BitVec.add_sub_cancel]]
  exact wIn_stack (outs := outs) hS

/-- The bytes of one of its outputs. -/
theorem wIn_out {S : Nat} {outs : List (BitVec 64 × Nat)} [h : WIn C (TaskW S outs m0)] {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ outs) :
    ∀ i < n, C.Wr (a + BitVec.ofNat 64 i) := fun _ hi ↦ h.sub _ (.inr ⟨_, ho, inRange_base_add hi⟩)

/-- **A walk from a cut whose writable regions the run may write.** -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.walkWr {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hp : NativeRustcX64.Placed code k) (hA : At2 k m0 fsz Out H A P g st rel) (hW : A.toCut.WIn C.Wr g) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually C.tr R st') lv) : Eventually C.tr R st :=
  At2.walkR C.lift hp hA (fun r b n hr i hi ↦ ⟨C.rdAll _, fun h ↦ hW r b n hr h i hi⟩) hw hret cont

/-- `walk_then`, where the run may write the environment's writable regions. -/
theorem walk_thenW {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env} (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState}
    {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo) (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) (hW : env.WIn C.Wr)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually C.tr R st') lv) : Eventually C.tr R st :=
  walk_thenR C.lift hp hw hwf hret (fun _ _ _ _ _ _ ↦ C.rdAll _) hW hpc hm cont

/-- `walk_cases`. -/
theorem walk_casesW {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env} (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState}
    {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hW : env.WIn C.Wr)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually C.tr R st') : Eventually C.tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR C.lift (run_reachesAcc hp hw hwf hret hm (fun _ _ _ _ _ _ ↦ C.rdAll _) hW) fun st ⟨lf, hlf, h⟩ ↦ cont lf hlf st h

/-- `exec_at_ro`. -/
theorem exec_atW {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec) (hW : env.WIn C.Wr) (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually C.tr R st') : Eventually C.tr R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact Eventually.thenR C.lift (exec_soundAcc hk hx hwf hret hm (fun _ _ _ _ _ _ ↦ C.rdAll _) hW) fun st' h ↦ cont st' h.1 h.2

/-! ## Contracts -/

/-- **The sequential contract.** -/
theorem SpecW.spec {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
    (h : SpecW .seq entry P Q W) : Spec entry P Q := fun m hm ↦ h m ⟨hm, fun _ _ ↦ trivial⟩

theorem _root_.ProverAsm.Runtime.Spec.toW {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
    (h : Spec entry P Q) : SpecW .seq entry P Q W := fun m hm ↦ h m hm.1

/-- The contract as `At2.callR` takes it. -/
theorem SpecW.specR {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
    (h : SpecW C entry P Q W) : SpecR C.tr entry (fun m ↦ P m ∧ ∀ q, W m q → C.Wr q) Q := h

/-- A call site. -/
theorem SpecW.apply {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
    (h : SpecW C entry P Q W) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) (hW : ∀ q, W s.data q → C.Wr q) :
    Eventually C.tr (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  cases hpc
  exact h m ⟨hP, hW⟩

theorem SpecViaW.apply {Stp : MachineState → Prop} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    {W : MachineData → BitVec 64 → Prop} (h : SpecViaW C Stp entry P Q W) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data)
    (hW : ∀ q, W s.data q → C.Wr q) :
    Eventually C.tr (fun st ↦ (st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ Stp st) s := by
  obtain ⟨m, pc⟩ := s
  cases hpc
  exact h m hP hW

theorem _root_.ProverAsm.Runtime.MemcpySpec.toW {rt : Runtime} {S : Nat} (h : MemcpySpec rt S) : MemcpyW .seq rt S := fun m hm ↦ h m hm.1

theorem _root_.ProverAsm.Runtime.MemsetSpec.toW {rt : Runtime} {S : Nat} (h : MemsetSpec rt S) : MemsetW .seq rt S := fun m hm ↦ h m hm.1

/-- `memcpy` is one step of a claim. -/
theorem memcpyW_claim {rt : Runtime} {Wr : BitVec 64 → Prop} {S : Nat} (hS : rt.budget ≤ S) : MemcpyW (.claim rt Wr) rt.loose S := fun m ⟨⟨h1, h2, h3⟩, h4⟩ ↦
  memcpyR_claim hS m ⟨h1, h2, h3.call, fun _ _ ↦ trivial, h4⟩

theorem memsetW_claim {rt : Runtime} {Wr : BitVec 64 → Prop} {S : Nat} (hS : rt.budget ≤ S) : MemsetW (.claim rt Wr) rt.loose S := fun m ⟨⟨h1, h2, h3⟩, h4⟩ ↦
  memsetR_claim hS m ⟨h1, h2, h3.call, fun _ _ ↦ trivial, h4⟩

end

end ProverAsm.Runtime.X64
