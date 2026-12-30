module

public import ProverAsm.Runtime.X64.TlsPair
public import ProverAsm.Runtime.X64.TlsRun
public import Elf.X64.Sym.LoadBytes
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# A stub of `__tls_get_addr` whose results are open, at one site

`stub` answers the call of one thread-local pair. It leaves ANY value in RDI and in the 8 bytes below RSP: `bswap` of a
16-bit register has an undefined result in the semantics, which is each value. No other register, flag or byte changes
but RAX, the thread's block. So the machine's state after the linker's move is one of the outcomes (`pair_can`), and a
goal that the model reaches on this host is one that the machine with the move reaches (`toy_run`), for each program that
has one such pair. No fact about the code after the pair is used.
-/

open Kraken.X64 (Operation)

namespace ProverAsm.Runtime.TlsRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.TlsPair

@[expose] public section

/-- 16 open bits into the low part of `r`, and a turn by 16. Neither changes a flag. -/
def open16 (r : Reg64) : List Directive :=
  [ .instr (.regular .W64 .W16 (.bswap (.low r .W16))),
    .instr (.regular .W64 .W64 (.rorx (.low r .W64) (.reg (.low r .W64)) (.int64 16))) ]

/-- Any value into `r`. -/
def openReg (r : Reg64) : List Directive := open16 r ++ (open16 r ++ (open16 r ++ open16 r))

/-- The stub's end: any value over the return address, any value in RDI, RSP as before the call, RAX the block `tb`, and
the jump to the directive after the pair. -/
def stubEnd (tb : BitVec 64) (back : Int64) : List Directive :=
  [ .instr (.regular .W64 .W64 (.lea (.low .rsp .W64) { base := some (.reg .rsp), idx := none, disp := .int64 8 })),
    .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.imm (.int64 (.ofBitVec tb))))),
    .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.int64 back) .after_current_instruction)))) ]

def stubStore : List Directive :=
  [ .instr (.regular .W64 .W64 (.mov (.mem { base := some (.reg .rsp), idx := none, disp := .int64 0 })
      (.regOrMem (.reg (.low .rax .W64))))) ]

/-- The stub, for the thread's block `tb` and the address `back` of the directive after the pair. -/
def stub (tb : BitVec 64) (back : Int64) : List Directive :=
  openReg .rax ++ (stubStore ++ (openReg .rdi ++ stubEnd tb back))

/-- `m` with `x` in `r`. -/
def rput (m : MachineData) (r : Reg64) (x : BitVec 64) : MachineData := { m with regs := m.regs.set64 r x }

/-- One round of `open16`. -/
def turn (x : BitVec 64) (v : BitVec 16) : BitVec 64 := (x.replaceLow v).rotateRight 16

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

/-! ## Steps that can be taken -/

section
variable [Host] {Q : MachineState → Prop} {k : Nat} {m : MachineData} {t u : MachineState}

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

theorem can_turn {r : Reg64} (hp : (open16 r).IsInfixAt Host.prog k) (hQ : ∀ m', ∀ j < 2, ¬ Q ⟨m', Host.addrOf (k + j)⟩)
    (v : BitVec 16) (c : Can (step1 Host.exe) Q ⟨rput m r (turn (m.regs.get64 r) v), Host.addrOf (k + 2)⟩ u) :
    Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ u := by
  unfold open16 at hp
  refine can_interp (t := ⟨rput m r ((m.regs.get64 r).replaceLow v), Host.addrOf (k + 1)⟩) hp.cons.1 (hQ m 0 (by decide))
    (fun P hP ↦ ?_) ?_
  · simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All] at hP
    exact hP v
  refine can_interp (t := ⟨rput m r (turn (m.regs.get64 r) v), Host.addrOf (k + 2)⟩) hp.cons.2.cons.1
    (hQ _ 1 (by decide)) (fun P hP ↦ ?_) c
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, get_low,
    MachineData.setReg, Reg64s.set, ConstExpr.interp!, get_rput, low, BitVec.setWidth_eq] at hP
  rw [show ((16 : Int64).toBitVec.take 8).toNat &&& 0x3f = 16 by decide] at hP
  have hP : P ⟨rput (rput m r ((m.regs.get64 r).replaceLow v)) r (((m.regs.get64 r).replaceLow v).rotateRight 16),
    Host.addrOf (k + 2)⟩ := hP
  rwa [rput_twice] at hP

/-- **Any value can come into `r`**, with all else as before. -/
theorem can_open {r : Reg64} (hp : (openReg r).IsInfixAt Host.prog k) (hQ : ∀ m', ∀ j < 8, ¬ Q ⟨m', Host.addrOf (k + j)⟩)
    (y : BitVec 64) (c : Can (step1 Host.exe) Q ⟨rput m r y, Host.addrOf (k + 8)⟩ u) :
    Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ u := by
  unfold openReg at hp
  obtain ⟨h1, hp⟩ := hp.append
  obtain ⟨h2, hp⟩ := hp.append
  obtain ⟨h3, h4⟩ := hp.append
  refine can_turn h1 (fun m' j hj ↦ hQ m' j (by omega)) (y.extractLsb' 0 16) ?_
  refine can_turn h2 (fun m' j hj ↦ Nat.add_assoc k 2 j ▸ hQ m' (2 + j) (by omega)) (y.extractLsb' 16 16) ?_
  refine can_turn h3 (fun m' j hj ↦ Nat.add_assoc k 4 j ▸ hQ m' (4 + j) (by omega)) (y.extractLsb' 32 16) ?_
  refine can_turn h4 (fun m' j hj ↦ Nat.add_assoc k 6 j ▸ hQ m' (6 + j) (by omega)) (y.extractLsb' 48 16) ?_
  simp only [rput_twice, get_rput, turn_four]
  exact c

omit [Host] in
/-- A store of a word to memory that is there. -/
theorem all_store {m : MachineData} {a a' v : BitVec 64} {ret : MachineData → Effects} {P : MachineState → Prop}
    (h : (m.store a' (w := .W64) v ret).All P) (ha : a' = a) (hmap : ∀ i < 8, (m.dmem.get? (a + BitVec.ofNat 64 i)).isSome) :
    (ret { m with dmem := Mem.storeInt m.dmem a 8 v.toInt }).All P := by
  subst ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (loadInt_isSome_of_get? m.dmem _ 8 hmap)
  unfold MachineData.store at h
  rw [Kraken.Effects.All_require_write_access] at h
  simp only [Width.bytes, hy] at h
  exact h

omit [Host] in
theorem signed_addr (x : BitVec 64) : (@BitVec.toAddressSize ⟨.W64⟩ x).signed = x.toInt := by
  have h : @BitVec.toAddressSize ⟨.W64⟩ x = x := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toAddressSize, BitVec.take, Width.bits]
  rw [h]
  rfl

omit [Host] in
/-- RSP with a displacement. -/
theorem rsp_addr (x : BitVec 64) (c : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (x.toInt + 0 + c.toInt)) = x + c.toBitVec := by
  rw [BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

omit [Host] in
theorem back_eq (a b : Int64) : a + (b - a) = b := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add, Int64.toBitVec_sub, BitVec.add_comm, BitVec.sub_add_cancel]

theorem can_store (hp : stubStore.IsInfixAt Host.prog k) (hQ : ¬ Q ⟨m, Host.addrOf k⟩)
    (hmap : ∀ i < 8, (m.dmem.get? (m.regs.get64 .rsp + BitVec.ofNat 64 i)).isSome)
    (c : Can (step1 Host.exe) Q ⟨{ m with dmem := Mem.storeInt m.dmem (m.regs.get64 .rsp) 8 (m.regs.get64 .rax).toInt },
      Host.addrOf (k + 1)⟩ u) : Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ u := by
  unfold stubStore at hp
  refine can_interp hp.cons.1 hQ (fun P hP ↦ ?_) c
  simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, get_low,
    MachineData.set, AddrExpr.interp, ConstExpr.interp!, Kraken.Effects.All, signed_addr] at hP
  have hP := all_store hP ((rsp_addr (m.regs.get64 .rsp) 0).trans (BitVec.add_zero _)) hmap
  rw [show low .W64 (m.regs.get64 .rax) = m.regs.get64 .rax from BitVec.setWidth_eq _] at hP
  exact hP

theorem can_end {tb : BitVec 64} {back : Int64} (hp : (stubEnd tb back).IsInfixAt Host.prog k)
    (hQ : ∀ m', ∀ j < 3, ¬ Q ⟨m', Host.addrOf (k + j)⟩)
    {m1 : MachineData} (e : rput (rput m .rsp (m.regs.get64 .rsp + 8#64)) .rax tb = m1)
    (c : Can (step1 Host.exe) Q ⟨m1, back⟩ u) : Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ u := by
  subst e
  unfold stubEnd at hp
  refine can_interp (t := ⟨rput m .rsp (m.regs.get64 .rsp + 8#64), Host.addrOf (k + 1)⟩) hp.cons.1 (hQ m 0 (by decide))
    (fun P hP ↦ ?_) ?_
  · simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, MachineData.setReg, Reg64s.set,
      AddrExpr.interp, ConstExpr.interp!, signed_addr] at hP
    exact (congrArg (fun v ↦ P ⟨rput m .rsp v, Host.addrOf (k + 1)⟩) (rsp_addr (m.regs.get64 .rsp) 8)).mp hP
  refine can_interp (t := ⟨rput (rput m .rsp (m.regs.get64 .rsp + 8#64)) .rax tb, Host.addrOf (k + 2)⟩) hp.cons.2.cons.1
    (hQ _ 1 (by decide)) (fun P hP ↦ ?_) ?_
  · simp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, Kraken.Effects.All, MachineData.set,
      MachineData.setReg, Reg64s.set, ConstExpr.interp!, BitVec.truncate_eq_setWidth] at hP
    exact (BitVec.setWidth_eq tb ▸ hP :)
  refine can_interp hp.cons.2.cons.2.cons.1 (hQ _ 2 (by decide)) (fun P hP ↦ ?_) c
  simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All, ConstExpr.interp!,
    back_eq, Int64.ofBitVec_toBitVec] at hP
  exact hP

end

/-! ## The site -/

public section
variable [Host] {Q : MachineState → Prop} {k ks : Nat} {ld : _root_.Label} {tb : BitVec 64} {m : MachineData}

/-- No goal is inside the pair or the stub. -/
def Outside [Host] (Q : MachineState → Prop) (k ks : Nat) : Prop :=
  (∀ m', ∀ j < 2, ¬ Q ⟨m', Host.addrOf (k + j)⟩) ∧ ∀ m', ∀ j < 20, ¬ Q ⟨m', Host.addrOf (ks + j)⟩

omit [Host] in
/-- The registers after the pair and the stub, with the old RDI. -/
private theorem regs_back (g : Reg64s) (A R y tb : BitVec 64) (hR : R + 8#64 = g.get64 .rsp) :
    (((((g.set64 .rdi A).set64 .rsp R).set64 .rax y).set64 .rdi (g.get64 .rdi)).set64 .rsp (R + 8#64)).set64 .rax tb =
      g.set64 .rax tb := by
  rw [hR]
  cases g
  rfl

/-- **The state after the move is one of the model's outcomes** at the pair, where the stack has 8 bytes. -/
theorem pair_can (hk : (pairCode ld).IsInfixAt Host.prog k) (hs : (stub tb (Host.addrOf (k + 2))).IsInfixAt Host.prog ks)
    (hl : Kraken.label! "__tls_get_addr@PLT" = Host.addrOf ks) (hQ : Outside Q k ks)
    (hmap : ∀ i < 8, (m.dmem.get? (rspOf m - 8#64 + BitVec.ofNat 64 i)).isSome) :
    Can (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ ⟨movRax m tb, Host.addrOf (k + 2)⟩ := by
  unfold pairCode at hk
  generalize hA : (Kraken.label! ld).toBitVec = A
  refine can_interp (t := ⟨rput m .rdi A, Host.addrOf (k + 1)⟩) hk.cons.1 (hQ.1 m 0 (by decide)) (fun P hP ↦ ?_) ?_
  · simp only [Directive.interp, Instr.interp, Operation.interp, Kraken.Effects.All, MachineData.setReg, Reg64s.set,
      AddrExpr.interp, ConstExpr.interp!] at hP
    have e : BitVec.setWidth 64 (BitVec.ofInt 64 ((Host.addrOf (k + 1)).toInt + 0 +
        (Kraken.label! ld - Host.addrOf (k + 1)).toInt)) = A := by
      rw [← hA, BitVec.setWidth_eq, Int.add_zero, BitVec.ofInt_add, Int64.toInt, Int64.toInt, BitVec.ofInt_toInt,
        BitVec.ofInt_toInt, ← Int64.toBitVec_add, back_eq]
    exact (congrArg (fun v ↦ P ⟨rput m .rdi v, Host.addrOf (k + 1)⟩) e).mp hP
  refine can_interp (t := ⟨called m A (Host.addrOf (k + 2)), Host.addrOf ks⟩) hk.cons.2.cons.1 (hQ.1 _ 1 (by decide))
    (fun P hP ↦ ?_) ?_
  · simp only [Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All,
      ConstExpr.interp!] at hP
    have hP := all_store hP rfl hmap
    simp only [back_eq, Int64.ofBitVec_toBitVec, hl, Kraken.Effects.All] at hP
    exact hP
  obtain ⟨y, hy⟩ := store_back hmap (Host.addrOf (k + 2)).toBitVec.toInt
  unfold stub at hs
  obtain ⟨h1, hs⟩ := hs.append
  obtain ⟨h2, hs⟩ := hs.append
  obtain ⟨h3, h4⟩ := hs.append
  have hr : rspOf m - 8#64 + 8#64 = m.regs.get64 .rsp := BitVec.sub_add_cancel _ _
  refine can_open h1 (fun m' j hj ↦ hQ.2 m' j (by omega)) y ?_
  refine can_store h2 (hQ.2 _ 8 (by decide)) (fun i hi ↦ kept_storeInt _ _ _ _ (hmap i hi)) ?_
  refine can_open h3 (fun m' j hj ↦ Nat.add_assoc ks 9 j ▸ hQ.2 m' (9 + j) (by omega)) (m.regs.get64 .rdi) ?_
  refine can_end h4 (fun m' j hj ↦ Nat.add_assoc ks 17 j ▸ hQ.2 m' (17 + j) (by omega)) ?_ (.refl _)
  exact (congrArg (fun d ↦ ({ m with regs := _, dmem := d } : MachineData)) hy).trans
    (congrArg (fun g ↦ ({ m with regs := g } : MachineData)) (regs_back m.regs A _ y tb hr))

/-- **A whole run with one site.** On the host with the stub, a goal that the model inevitably reaches is one that the
machine reaches, which makes the linker's move at the pair. Else it comes to the pair in a state where the thread
pointer's word is wrong or the stack has no 8 bytes more. The code after the pair is not looked at. -/
theorem toy_run (hk : (pairCode ld).IsInfixAt Host.prog k) (h7 : Host.layout.size k = 7) (h5 : Host.layout.size (k + 1) = 5)
    (hs : (stub tb (Host.addrOf (k + 2))).IsInfixAt Host.prog ks)
    (hl : Kraken.label! "__tls_get_addr@PLT" = Host.addrOf ks) (hQ : Outside Q k ks) {s : MachineState}
    (h : Eventually (step1 Host.exe) Q s) :
    Eventually (siteStep (step1 Host.exe) (·.pc = Host.addrOf k) (MovFs0 tb))
      (fun s ↦ Q s ∨ s.pc = Host.addrOf k ∧ ¬ (WordAt s.data.dmem tb 8 tb.toNat ∧
        ∀ i < 8, (s.data.dmem.get? (rspOf s.data - 8#64 + BitVec.ofNat 64 i)).isSome)) s := by
  refine run_sites (fun s hpc ⟨hw, hmap⟩ ↦ ⟨⟨_, _, hw, rfl⟩, ?_⟩) h
  rintro _ ⟨w, hw', rfl⟩
  obtain ⟨m, pc⟩ := s
  obtain rfl : pc = Host.addrOf k := hpc
  obtain rfl : w = tb.toNat := hw'.2.symm.trans hw.2
  have hn := pair_next hk h7 h5
  have hc := pair_can hk hs hl hQ hmap
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  dsimp only
  rw [← hn]
  generalize ht : (⟨movRax m tb, Host.addrOf (k + 2)⟩ : MachineState) = t at hc
  cases hc with
  | refl =>
    have hp : Host.addrOf (k + 2) = Host.addrOf k := congrArg (·.pc) ht
    rw [hn] at hp
    have := congrArg Int64.toBitVec hp
    rw [Int64.toBitVec_add, show (12 : Int64).toBitVec = 12#64 from rfl] at this
    bv_omega
  | step _ hr hc => exact ⟨_, hr, hc⟩

end

end ProverAsm.Runtime.TlsRun
