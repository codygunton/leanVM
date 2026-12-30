module

public import ProverAsm.Runtime.X64.TlsWeak
public import ProverAsm.Runtime.X64.TlsRun
public import Elf.X64.Sym.LoadBytes
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# A `__tls_get_addr` whose RDI and return slot are open

`stub` is a model function for `__tls_get_addr`. For each caller it returns to the return address on its stack, with
RAX the thread's block plus the index's offset. At the one return address `back` it leaves ANY value in RDI and in the 8
bytes that held the return address: `bswap` of a 16-bit register has an undefined result in the semantics, which is each
value. No other register, flag or byte changes, for any caller.

Here are the function and the steps of its instructions; `TlsStubRun` has what it does.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

@[expose] public section

/-- A 64-bit instruction. -/
abbrev i64 (op : Operation .W64) : Directive := .instr (.regular .W64 .W64 op)

/-- The bytes at a register plus `c`. -/
abbrev at_ (r : Reg64) (c : Int64) : AddrExpr := { base := some (.reg r), idx := none, disp := .int64 c }

/-- 16 open bits into the low part of `r`, and a turn by 16. Neither changes a flag. -/
def open16 (r : Reg64) : List Directive :=
  [ .instr (.regular .W64 .W16 (.bswap (.low r .W16))), i64 (.rorx (.low r .W64) (.reg (.low r .W64)) (.int64 16)) ]

/-- Any value into `r`. -/
def openReg (r : Reg64) : List Directive := open16 r ++ (open16 r ++ (open16 r ++ open16 r))

def openLabel : Label := ".Ltls_open"

/-- The entry, and the return to a caller that is not at `back`. RCX is put aside in RDI, and comes back. -/
def stubHead (tb : BitVec 64) (back : Int64) : List Directive :=
  [ .label "__tls_get_addr",
    i64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem (at_ .rdi 8)))),
    i64 (.lea (.low .rax .W64) (at_ .rax (.ofBitVec tb))),
    i64 (.mov (.reg (.low .rdi .W64)) (.regOrMem (.mem (at_ .rsp 0)))),
    i64 (.lea (.low .rdi .W64) (at_ .rdi (-back))),
    i64 (.xchg (.reg (.low .rcx .W64)) (.low .rdi .W64)),
    i64 (.jrcxz openLabel),
    i64 (.xchg (.reg (.low .rcx .W64)) (.low .rdi .W64)),
    i64 .ret ]

/-- At `back`: RCX as it was. -/
def stubMid : List Directive := [ .label openLabel, i64 (.xchg (.reg (.low .rcx .W64)) (.low .rdi .W64)) ]

def stubStore : List Directive := [ i64 (.mov (.mem (at_ .rsp 0)) (.regOrMem (.reg (.low .rdi .W64)))) ]

def stubEnd (back : Int64) : List Directive :=
  [ i64 (.lea (.low .rsp .W64) (at_ .rsp 8)), i64 (.jmp (.rel (.sub (.int64 back) .after_current_instruction))) ]

/-- The function, for the thread's block `tb`. -/
def stub (tb : BitVec 64) (back : Int64) : List Directive :=
  stubHead tb back ++ (stubMid ++ (openReg .rdi ++ (stubStore ++ (openReg .rdi ++ stubEnd back))))

/-- `m` with `x` in `r`. -/
def rput (m : MachineData) (r : Reg64) (x : BitVec 64) : MachineData := { m with regs := m.regs.set64 r x }

/-- One round of `open16`. -/
def turn (x : BitVec 64) (v : BitVec 16) : BitVec 64 := (x.replaceLow v).rotateRight 16

/-- The state at the return to the caller of `m`: RAX is `a`, RDI is `v`, the memory is `d`, all else is as at `m`. -/
def out (m : MachineData) (a v : BitVec 64) (d : DataMem) : MachineData :=
  { m with regs := ((m.regs.set64 .rax a).set64 .rdi v).set64 .rsp (rspOf m + 8#64), dmem := d }

/-- What the function gives in RAX. -/
def result (tb : BitVec 64) (m : MachineData) : BitVec 64 := tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8)

/-- **What the caller of `m` gets**: it goes on at its own return address, and only RAX (the result), RSP (the return), RDI
and the 8 bytes of the return address differ. -/
def Ret (tb : BitVec 64) (m : MachineData) (st : MachineState) : Prop :=
  ∃ v d, SameOutside m.dmem d (InRange (rspOf m) 8) ∧ Kept m.dmem d ∧ st = ⟨out m (result tb m) v d, retOf m⟩

end

/-! ## Values -/

theorem turn_four (x y : BitVec 64) : turn (turn (turn (turn x (y.extractLsb' 0 16)) (y.extractLsb' 16 16))
    (y.extractLsb' 32 16)) (y.extractLsb' 48 16) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [turn, BitVec.replaceLow, BitVec.drop, BitVec.append_eq, BitVec.getLsbD_rotateRight, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  grind

theorem set64_twice (g : Reg64s) (r : Reg64) (a b : BitVec 64) : (g.set64 r a).set64 r b = g.set64 r b := by
  cases r <;> rfl

theorem get_rput (m : MachineData) (r : Reg64) (x : BitVec 64) : (rput m r x).regs.get64 r = x := get64_set64_self _ _ _

theorem rput_twice (m : MachineData) (r : Reg64) (a b : BitVec 64) : rput (rput m r a) r b = rput m r b :=
  congrArg (fun g ↦ { m with regs := g }) (set64_twice _ _ _ _)

theorem get_set (g : Reg64s) (r r' : Reg64) (v : BitVec 64) :
    (g.set64 r v).get64 r' = if r = r' then v else g.get64 r' := by
  split
  · next h => rw [← h, get64_set64_self]
  · next h => exact get64_set64_ne _ _ h

/-- Two machines with the same registers, vector registers, flags and memory. -/
theorem machine_ext {a b : MachineData} (h : ∀ r, a.regs.get64 r = b.regs.get64 r) (h1 : a.zmms = b.zmms)
    (h2 : a.status = b.status) (h3 : a.df = b.df) (h4 : a.dmem = b.dmem) : a = b := by
  have hr : a.regs = b.regs := by
    generalize a.regs = g at h
    generalize b.regs = g' at h
    cases g; cases g'
    have := h .rax; have := h .rbx; have := h .rcx; have := h .rdx; have := h .rsi; have := h .rdi
    have := h .rsp; have := h .rbp; have := h .r8; have := h .r9; have := h .r10; have := h .r11
    have := h .r12; have := h .r13; have := h .r14; have := h .r15
    simp_all [Reg64s.get64, UInt64.toBitVec_inj]
  obtain ⟨_, _, _, _, _⟩ := a
  obtain ⟨_, _, _, _, _⟩ := b
  simp_all

/-- The machine `m'` is `m` but for RAX, RDI, RCX, RSP and the memory, whose values are given. -/
structure Cur (m : MachineData) (a v c s : BitVec 64) (d : DataMem) (m' : MachineData) : Prop where
  get : ∀ r, m'.regs.get64 r = match r with
    | .rax => a | .rdi => v | .rcx => c | .rsp => s | r => m.regs.get64 r
  zmms : m'.zmms = m.zmms
  status : m'.status = m.status
  df : m'.df = m.df
  mem : m'.dmem = d

section
variable {m m1 m2 : MachineData} {a v c s : BitVec 64} {d : DataMem}

theorem Cur.start (m : MachineData) :
    Cur m (m.regs.get64 .rax) (m.regs.get64 .rdi) (m.regs.get64 .rcx) (m.regs.get64 .rsp) m.dmem m :=
  ⟨fun r ↦ by cases r <;> rfl, rfl, rfl, rfl, rfl⟩

theorem Cur.at_rax (h : Cur m a v c s d m1) : m1.regs.get64 .rax = a := h.get .rax

theorem Cur.at_rdi (h : Cur m a v c s d m1) : m1.regs.get64 .rdi = v := h.get .rdi

theorem Cur.at_rcx (h : Cur m a v c s d m1) : m1.regs.get64 .rcx = c := h.get .rcx

theorem Cur.at_rsp (h : Cur m a v c s d m1) : m1.regs.get64 .rsp = s := h.get .rsp

theorem Cur.eq (h1 : Cur m a v c s d m1) (h2 : Cur m a v c s d m2) : m1 = m2 :=
  machine_ext (fun r ↦ (h1.get r).trans (h2.get r).symm) (h1.zmms.trans h2.zmms.symm) (h1.status.trans h2.status.symm)
    (h1.df.trans h2.df.symm) (h1.mem.trans h2.mem.symm)

theorem Cur.rax (h : Cur m a v c s d m1) (x : BitVec 64) : Cur m x v c s d (rput m1 .rax x) :=
  ⟨fun r ↦ (get_set _ _ _ _).trans (by cases r <;> simp [h.get]), h.zmms, h.status, h.df, h.mem⟩

theorem Cur.rdi (h : Cur m a v c s d m1) (x : BitVec 64) : Cur m a x c s d (rput m1 .rdi x) :=
  ⟨fun r ↦ (get_set _ _ _ _).trans (by cases r <;> simp [h.get]), h.zmms, h.status, h.df, h.mem⟩

theorem Cur.rcx (h : Cur m a v c s d m1) (x : BitVec 64) : Cur m a v x s d (rput m1 .rcx x) :=
  ⟨fun r ↦ (get_set _ _ _ _).trans (by cases r <;> simp [h.get]), h.zmms, h.status, h.df, h.mem⟩

theorem Cur.rsp (h : Cur m a v c s d m1) (x : BitVec 64) : Cur m a v c x d (rput m1 .rsp x) :=
  ⟨fun r ↦ (get_set _ _ _ _).trans (by cases r <;> simp [h.get]), h.zmms, h.status, h.df, h.mem⟩

theorem Cur.dmem (h : Cur m a v c s d m1) (d' : DataMem) : Cur m a v c s d' { m1 with dmem := d' } :=
  ⟨h.get, h.zmms, h.status, h.df, rfl⟩

theorem Cur.out (m : MachineData) (a v : BitVec 64) (d : DataMem) :
    Cur m a v (m.regs.get64 .rcx) (rspOf m + 8#64) d (out m a v d) :=
  (((Cur.start m).rax a).rdi v).rsp _ |>.dmem d

end

/-- A word of a memory, stored again over other bytes at its own address, gives the memory back. -/
theorem store_back {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, (d.get? (a + BitVec.ofNat 64 i)).isSome) (x : Int) :
    ∃ y : BitVec 64, Mem.storeInt (Mem.storeInt d a 8 x) a 8 y.toInt = d := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (loadInt_isSome_of_get? d a 8 h)
  have h0 : v = Int.ofBytes ((List.range 8).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    rw [loadInt_of_get? d a 8 (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
      rw [hb]; rfl] at hv
    exact (Option.some.inj hv).symm
  have hp : 0 ≤ v := h0 ▸ Int.ofBytes_ge_zero _
  have hl : v < 256 ^ 8 := by
    have := Int.ofBytes_lt ((List.range 8).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0)
    rwa [← h0, List.length_map, List.length_range] at this
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  have hn : n < 2 ^ 64 := by omega
  refine ⟨BitVec.ofNat 64 n, Std.ExtHashMap.ext_getElem? fun q ↦ ?_⟩
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_storeInt _ a q 8 _ (by decide)]
  split
  · next hq =>
    have hw : Mem.loadInt d a 8 = some (((BitVec.ofNat 64 n).toNat : Nat) : Int) := by
      rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    have h1 := toBytes_setWidth (BitVec.ofNat 64 n) 8 (q - a).toNat hq
    have h2 := get?_of_loadInt hw hq
    have ha : a + BitVec.ofNat 64 (q - a).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [ha] at h2
    rw [h2]
    simpa [byteOf] using h1
  · next hq => rw [get?_storeInt _ a q 8 _ (by decide), ite_eq_right hq]

theorem signed_addr (x : BitVec 64) : (@BitVec.toAddressSize ⟨.W64⟩ x).signed = x.toInt := by
  have h : @BitVec.toAddressSize ⟨.W64⟩ x = x := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toAddressSize, BitVec.take, Width.bits]
  rw [h]
  rfl

/-- A register with a displacement. -/
theorem rsp_addr (x : BitVec 64) (c : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (x.toInt + 0 + c.toInt)) = x + c.toBitVec := by
  rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem back_eq (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]


/-- A word is its bytes. -/
theorem wordOf_eq_ofBytes (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a n = Nat.ofBytes ((List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih, List.map_singleton,
      List.map_singleton, List.sum_singleton, natOfBytes_append_single, List.length_map, List.length_range,
      Nat.mul_comm]

/-- 8 mapped bytes load as their word. -/
theorem load_word {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, (d.get? (a + BitVec.ofNat 64 i)).isSome) :
    Mem.loadInt d a 8 = some (wordOf d a 8 : Int) := by
  rw [loadInt_of_get? d a 8 (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ ?_, ofBytes_natCast,
    ← wordOf_eq_ofBytes]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hb]
  rfl

theorem all_load {m : MachineData} {a : BitVec 64} {ret : BitVec 64 → MachineData → Effects} {P : MachineState → Prop} {y : Int}
    (hy : Mem.loadInt m.dmem a 8 = some y) :
    (m.load a .W64 ret).All P ↔ (ret (BitVec.ofInt 64 y) m).All P := by
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access]
  simp only [Width.bytes, hy]

theorem all_store {m : MachineData} {a v : BitVec 64} {ret : MachineData → Effects} {P : MachineState → Prop} {y : Int}
    (hy : Mem.loadInt m.dmem a 8 = some y) :
    (m.store a (w := .W64) v ret).All P ↔ (ret { m with dmem := Mem.storeInt m.dmem a 8 v.toInt }).All P := by
  unfold MachineData.store
  rw [Kraken.Effects.All_require_write_access]
  simp only [Width.bytes, hy]

/-- The parts of the function. -/
theorem stub_parts {l : List Directive} {tb : BitVec 64} {back : Int64} {k : Nat} (h : (stub tb back).IsInfixAt l k) :
    (stubHead tb back).IsInfixAt l k ∧ stubMid.IsInfixAt l (k + 9) ∧ (openReg .rdi).IsInfixAt l (k + 11) ∧
      stubStore.IsInfixAt l (k + 19) ∧ (openReg .rdi).IsInfixAt l (k + 20) ∧ (stubEnd back).IsInfixAt l (k + 28) := by
  have e1 : (stubHead tb back).length = 9 := rfl
  have e2 : stubMid.length = 2 := rfl
  have e3 : (openReg .rdi).length = 8 := rfl
  have e4 : stubStore.length = 1 := rfl
  unfold stub at h
  obtain ⟨h1, h⟩ := h.append
  obtain ⟨h2, h⟩ := h.append
  obtain ⟨h3, h⟩ := h.append
  obtain ⟨h4, h⟩ := h.append
  obtain ⟨h5, h6⟩ := h.append
  rw [e1] at h2 h3 h4 h5 h6
  rw [e2] at h3 h4 h5 h6
  rw [e3] at h4 h5 h6
  rw [e4] at h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Goals that a step carries back -/

@[expose] public section

/-- The step of the directive `d` at `k`, from `m`, is into `t` alone. -/
def Into [Host] (d : Directive) (k : Nat) (m : MachineData) (t : MachineState) : Prop :=
  ∀ P : MachineState → Prop, (d.interp m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
    (fun s' ↦ .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).All P ↔ P t

/-- `G` holds before a step where it holds after it, for the steps at the places `N`. -/
def Back [Host] (N : Nat → Prop) (G : MachineState → Prop) : Prop :=
  ∀ {k d m t}, Host.prog[k]? = some d → N k → Into d k m t → G t → G ⟨m, Host.addrOf k⟩

end

section
variable [Host] {Q G : MachineState → Prop} {N : Nat → Prop} {k : Nat} {m : MachineData} {t u : MachineState}

theorem infix_of_get {d : Directive} (h : Host.prog[k]? = some d) : ∃ p, (d :: p).IsInfixAt Host.prog k :=
  ⟨[], List.isInfixAt_iff_getElem?.mpr fun n hn ↦ by
    obtain rfl : n = 0 := by simpa using hn
    simpa using h⟩

public theorem back_eventually : Back (fun _ ↦ True) (Eventually (step1 Host.exe) Q) := fun hd _ hi hg ↦
  (Host.eventually_of_interp (infix_of_get hd).choose_spec ((hi (· = _)).mpr rfl)).bind fun _ e ↦ e ▸ hg

/-- One directive: what its semantics leaves open can happen. -/
theorem can_interp {d : Directive} (hd : Host.prog[k]? = some d) (hQ : ¬ Q ⟨m, Host.addrOf k⟩)
    (h : ∀ P : MachineState → Prop, (d.interp m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' ↦ .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).All P → P t)
    (c : Can (step1 Host.exe) Q t u) : Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ u := by
  have hsucc := Host.addrOf_succ hd
  match hsize : Host.layout.size k with
  | 0 =>
    have haddr : Host.addrOf (k + 1) = Host.addrOf k := by simpa [hsize] using hsucc
    obtain rfl : t = ⟨m, Host.addrOf k⟩ := h (· = ⟨m, Host.addrOf k⟩) (by
      simp [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.All])
    exact c
  | _ + 1 =>
    refine .step hQ (fun P hP ↦ h P ?_) c
    unfold step1 Executable.step at hP
    dsimp only at hP
    rw [show Host.exe = Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
        (Host.directivesAtAddress_addrOf hd (by grind only))] at hP
    simp only [Directives.interp, hsucc, hsize] at hP ⊢
    exact hP

/-- A directive with bytes: what its semantics leaves open can happen in ONE step. -/
public theorem takes_interp {d : Directive} (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k)
    (h : ∀ P : MachineState → Prop, (d.interp m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' ↦ .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).All P → P t)
    (P : MachineState → Prop) (hP : step1 Host.exe ⟨m, Host.addrOf k⟩ P) : P t := by
  have hsucc := Host.addrOf_succ hd
  refine h P ?_
  unfold step1 Executable.step at hP
  dsimp only at hP
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)] at hP
  simp only [Directives.interp, hsucc] at hP ⊢
  exact hP

public theorem back_can : Back (fun k ↦ ∀ m, ¬ Q ⟨m, Host.addrOf k⟩) (fun s ↦ Can (step1 Host.exe) Q s u) :=
  fun hd hn hi hg ↦ can_interp hd (hn _) (fun P ↦ (hi P).mp) hg

/-! ## The instructions -/

omit [Host] in
theorem c0 : (0 : Int64).toBitVec = 0#64 := by decide

omit [Host] in
theorem c8 : (8 : Int64).toBitVec = 8#64 := by decide


theorem into_label {l : Label} : Into (.label l) k m ⟨m, Host.addrOf (k + 1)⟩ := fun _ ↦ Iff.rfl

theorem into_load {r b : Reg64} {c : Int64} {cb : BitVec 64} {y : Int} (hc : c.toBitVec = cb)
    (h : Mem.loadInt m.dmem (m.regs.get64 b + cb) 8 = some y) :
    Into (i64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem (at_ b c))))) k m
      ⟨rput m r (BitVec.ofInt 64 y), Host.addrOf (k + 1)⟩ := fun P ↦ by
  rw [← hc, ← rsp_addr] at h
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, AddrExpr.interp,
    ConstExpr.interp!, Kraken.Effects.All, signed_addr]
  exact all_load h

theorem into_lea {r b : Reg64} {c : Int64} {cb : BitVec 64} (hc : c.toBitVec = cb) :
    Into (i64 (.lea (.low r .W64) (at_ b c))) k m ⟨rput m r (m.regs.get64 b + cb), Host.addrOf (k + 1)⟩ := fun P ↦ by
  subst hc
  simp only [Directive.interp, Instr.interp, Operation.interp, AddrExpr.interp, ConstExpr.interp!, Kraken.Effects.All,
    signed_addr]
  exact iff_of_eq (congrArg (fun v ↦ P ⟨rput m r v, Host.addrOf (k + 1)⟩) (rsp_addr _ _))

theorem into_xchg {r r' : Reg64} : Into (i64 (.xchg (.reg (.low r .W64)) (.low r' .W64))) k m
    ⟨rput (rput m r (m.regs.get64 r')) r' (m.regs.get64 r), Host.addrOf (k + 1)⟩ := fun P ↦ by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, get_low, low_W64]
  exact Iff.rfl

theorem into_jrcxz {l : Label} : Into (i64 (.jrcxz l)) k m
    ⟨m, if m.regs.get64 .rcx = 0 then Kraken.label! l else Host.addrOf (k + 1)⟩ := fun P ↦ by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  have e : m.regs.get (Reg.low .rcx .W64) = m.regs.get64 .rcx := (get_low _ _ _).trans (low_W64 _)
  change (if (m.regs.get (Reg.low .rcx .W64) == 0) = true then _ else _ : Effects).All P ↔ _
  rw [e]
  by_cases h : m.regs.get64 .rcx = 0
  · simp [h, Kraken.Effects.All]
  · have h' : ¬ m.regs.get64 .rcx = 0#64 := h
    simp [h', Kraken.Effects.All]

theorem into_ret {y : Int} (h : Mem.loadInt m.dmem (rspOf m) 8 = some y) :
    Into (i64 .ret) k m ⟨rput m .rsp (rspOf m + 8#64), .ofBitVec (BitVec.ofInt 64 y)⟩ := fun P ↦ by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  exact all_load h

theorem into_store {y : Int} (h : Mem.loadInt m.dmem (rspOf m) 8 = some y) {r : Reg64} :
    Into (i64 (.mov (.mem (at_ .rsp 0)) (.regOrMem (.reg (.low r .W64))))) k m
      ⟨{ m with dmem := Mem.storeInt m.dmem (rspOf m) 8 (m.regs.get64 r).toInt }, Host.addrOf (k + 1)⟩ := fun P ↦ by
  have e : BitVec.setWidth 64 (BitVec.ofInt 64 ((m.regs.get64 .rsp).toInt + 0 + (0 : Int64).toInt)) = rspOf m :=
    (rsp_addr _ 0).trans (BitVec.add_zero _)
  rw [← e] at h ⊢
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, get_low, low_W64,
    MachineData.set, AddrExpr.interp, ConstExpr.interp!, Kraken.Effects.All, signed_addr]
  exact all_store h

theorem into_jmp {a : Int64} : Into (i64 (.jmp (.rel (.sub (.int64 a) .after_current_instruction)))) k m ⟨m, a⟩ := fun P ↦ by
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All, ConstExpr.interp!,
    back_eq, Int64.ofBitVec_toBitVec]

theorem into_rorx {r : Reg64} {x : BitVec 64} (h : m.regs.get64 r = x) :
    Into (i64 (.rorx (.low r .W64) (.reg (.low r .W64)) (.int64 16))) k m
      ⟨rput m r (x.rotateRight 16), Host.addrOf (k + 1)⟩ := fun P ↦ by
  subst h
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, get_low, low_W64,
    ConstExpr.interp!]
  rw [show ((16 : Int64).toBitVec.take 8).toNat &&& 0x3f = 16 by decide]
  exact Iff.rfl

/-! ## An open register -/

theorem all_bswap {r : Reg64} {P : MachineState → Prop} :
    (Directive.interp (.instr (.regular .W64 .W16 (.bswap (.low r .W16)))) m
      ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ (fun s' ↦ .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩)).All P ↔
      ∀ v : BitVec 16, P ⟨rput m r ((m.regs.get64 r).replaceLow v), Host.addrOf (k + 1)⟩ := by
  simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All]
  exact Iff.rfl

theorem can_turn {r : Reg64} (hp : (open16 r).IsInfixAt Host.prog k) (hQ : ∀ j < 2, ∀ m', ¬ Q ⟨m', Host.addrOf (k + j)⟩)
    (v : BitVec 16) (c : Can (step1 Host.exe) Q ⟨rput m r (turn (m.regs.get64 r) v), Host.addrOf (k + 2)⟩ u) :
    Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ u := by
  unfold open16 at hp
  refine can_interp (t := ⟨rput m r ((m.regs.get64 r).replaceLow v), Host.addrOf (k + 1)⟩) hp.cons.1 (hQ 0 (by decide) m)
    (fun P hP ↦ all_bswap.mp hP v) (back_can hp.cons.2.cons.1 (hQ 1 (by decide)) (into_rorx (get_rput _ _ _)) ?_)
  rw [rput_twice]
  exact c

theorem run_turn {r : Reg64} (hp : (open16 r).IsInfixAt Host.prog k)
    (c : ∀ v, Eventually (step1 Host.exe) Q ⟨rput m r v, Host.addrOf (k + 2)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ := by
  unfold open16 at hp
  refine (Host.eventually_of_interp hp (post := fun st ↦ ∃ v, st = ⟨rput m r v, Host.addrOf (k + 1)⟩)
    (all_bswap.mpr fun v ↦ ⟨_, rfl⟩)).bind fun st ⟨v, e⟩ ↦ ?_
  subst e
  refine back_eventually hp.cons.2.cons.1 trivial (into_rorx (get_rput _ _ _)) ?_
  rw [rput_twice]
  exact c _

/-- **Any value can come into `r`**, with all else as before. -/
theorem can_open {r : Reg64} (hp : (openReg r).IsInfixAt Host.prog k) (hQ : ∀ j < 8, ∀ m', ¬ Q ⟨m', Host.addrOf (k + j)⟩)
    (y : BitVec 64) (c : Can (step1 Host.exe) Q ⟨rput m r y, Host.addrOf (k + 8)⟩ u) :
    Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ u := by
  unfold openReg at hp
  obtain ⟨h1, hp⟩ := hp.append
  obtain ⟨h2, hp⟩ := hp.append
  obtain ⟨h3, h4⟩ := hp.append
  refine can_turn h1 (fun j hj ↦ hQ j (by omega)) (y.extractLsb' 0 16) ?_
  refine can_turn h2 (fun j hj ↦ Nat.add_assoc k 2 j ▸ hQ (2 + j) (by omega)) (y.extractLsb' 16 16) ?_
  refine can_turn h3 (fun j hj ↦ Nat.add_assoc k 4 j ▸ hQ (4 + j) (by omega)) (y.extractLsb' 32 16) ?_
  refine can_turn h4 (fun j hj ↦ Nat.add_assoc k 6 j ▸ hQ (6 + j) (by omega)) (y.extractLsb' 48 16) ?_
  simp only [rput_twice, get_rput, turn_four]
  exact c

theorem run_open {r : Reg64} (hp : (openReg r).IsInfixAt Host.prog k)
    (c : ∀ v, Eventually (step1 Host.exe) Q ⟨rput m r v, Host.addrOf (k + 8)⟩) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ := by
  unfold openReg at hp
  obtain ⟨h1, hp⟩ := hp.append
  obtain ⟨h2, hp⟩ := hp.append
  obtain ⟨h3, h4⟩ := hp.append
  refine run_turn h1 fun v1 ↦ run_turn h2 fun v2 ↦ run_turn h3 fun v3 ↦ run_turn h4 fun v4 ↦ ?_
  simp only [rput_twice]
  exact c v4

end

end ProverAsm.Runtime.TlsRun
