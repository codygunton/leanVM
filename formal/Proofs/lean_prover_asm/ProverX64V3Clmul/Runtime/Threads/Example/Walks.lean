import ProverX64V3Clmul.Runtime.Threads.Example.Host
import ProverAsm.Runtime.X64.TlsPair

/-!
# One step of a thread, as the relation takes it (the examples' walks)

On any host:

- `call_stepS`: `call l` pushes the return address (one write span, the 8 bytes below RSP) and lands at `l`;
- `changed_nil`: a step that changes only its write spans needs no other entries (`Changed` with none);
- `moves_instr`: an instruction whose `stepS` has one end is a move to that end, with its spans' entries;
- `moves_lib`: a library call whose every guarantee holds of one end that changes no memory is a move there, with
  no entries;
- `exec_nolib`, `exec_lib`: the step of the relation these give (`Step.exec`).
-/

namespace ProverAsm.Threads.Example

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- The state after a `call` from `s`, the return address `ret` pushed. -/
def pushed (s : MachineData) (ret : Int64) : MachineData :=
  { s with regs := s.regs.set64 .rsp (rspOf s - 8#64), dmem := Mem.storeInt s.dmem (rspOf s - 8#64) 8 ret.toBitVec.toInt }

section
variable [Host]

/-- **`call l` in the relation's terms**: it writes the return address in the 8 bytes below RSP, its one write span,
and lands at `l` with RSP 8 lower. -/
theorem call_stepS {j : Nat} {l : String} (hj : Host.prog[j]? = some (callTo l)) {s : MachineData}
    (hnw : (rspOf s - 8#64).toNat + 8 ≤ 2 ^ 64) {v : Int} (hld : Mem.loadInt s.dmem (rspOf s - 8#64) 8 = some v) :
    stepS Host.exe ⟨s, Host.addrOf j⟩ fun st _ ws ↦
      st = ⟨pushed s (Host.addrOf (j + 1)), Kraken.label! l⟩ ∧
      ws = [Pool.span8 (rspOf s - 8#64) hnw] := by
  refine Pool.stepS_of_interp hj (Sym.instr_size_pos hj) ?_
  have hb : (Width.W64.bytesv : BitVec 64) = 8#64 := by decide
  simp only [callTo, Directive.interp, Instr.interp, AllS, Kraken.X64.Operation.interp, RelRegOrMem.interp,
    ConstExpr.interp!, MachineData.store, Kraken.require_access, hb]
  have h8 : ((s.regs.get64 .rsp - 8#64).toFin.castSucc : Nat) + (UInt64.ofNat Width.W64.bytes).toNat ≤
      UInt64.size := hnw
  have hld' : Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) 8 = some v := hld
  rw [dite_eq_left_of_eq_true (eq_true h8)]
  simp only [AllS, show Width.W64.bytes = 8 from rfl, hld', List.nil_append]
  have hpc : Int64.ofBitVec (Host.addrOf (j + 1) + (Kraken.label! l - Host.addrOf (j + 1))).toBitVec =
      Kraken.label! l := by
    rw [Int64.ofBitVec_toBitVec]
    apply Int64.toBitVec_inj.mp
    rw [Int64.toBitVec_add, Int64.toBitVec_sub]
    bv_omega
  refine ⟨?_, rfl⟩
  rw [hpc]
  rfl

end

/-- **A step that changes only bytes of its write spans needs no other entries.** -/
theorem changed_nil {nt : Bool} {d d' : DataMem} {ws : List (Std.Rco Kraken.AddressBound)}
    (h : ∀ a, (∀ sp ∈ ws, a ∉ addrs sp) → d.get? a = d'.get? a) : Changed nt d d' ws [] := by
  refine ⟨?_, fun e he ↦ by cases he⟩
  apply Std.ExtHashMap.ext_getElem?
  intro q
  rw [List.append_nil, ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, foldl_apply,
    get_foldl_put q _ _ (entries_bytes_val nt ws d'), entries_bytes_fst]
  split
  · rfl
  · rename_i hq
    exact h q fun sp hsp ha ↦ hq (List.mem_flatMap.mpr ⟨sp, hsp, ha⟩)

/-- The 8 bytes at `a`, stored whole: the store changes only them. -/
theorem changed_store8 {nt : Bool} {d : DataMem} {a : BitVec 64} (hnw : a.toNat + 8 ≤ 2 ^ 64) (v : Int) :
    Changed nt d (Mem.storeInt d a 8 v) [Pool.span8 a hnw] [] :=
  changed_nil fun q hq ↦ by
    rw [Sym.get?_storeInt _ _ _ _ _ (Nat.le_refl _)]
    have : ¬ (q - a).toNat < 8 := fun h ↦ hq _ List.mem_cons_self ((Pool.mem_span8 hnw q).2 h)
    simp only [this, ite_false]

/-- **The entries of a whole aligned 8-byte store**: one entry. -/
theorem entries_span8 {nt : Bool} {a : BitVec 64} (hnw : a.toNat + 8 ≤ 2 ^ 64) (hal : a.toNat % 8 = 0)
    (d : DataMem) : entriesOf nt [Pool.span8 a hnw] d =
      [⟨(addrs (Pool.span8 a hnw)).map fun q ↦ (q, d.get? q), nt, false⟩] := by
  have hwh : Whole (Pool.span8 a hnw) = true := by
    simp only [Whole, Pool.span8, Fin.val_castSucc, BitVec.val_toFin]
    simp [hal]
  simp [entriesOf, hwh]

/-- **One entry of a whole store lands it**: the memory is the store's. -/
theorem apply_span8 {nt : Bool} {d : DataMem} {a : BitVec 64} (hnw : a.toNat + 8 ≤ 2 ^ 64) (hal : a.toNat % 8 = 0)
    (v : Int) : Ent.apply d ⟨(addrs (Pool.span8 a hnw)).map fun q ↦ (q, (Mem.storeInt d a 8 v).get? q), nt, false⟩ =
      Mem.storeInt d a 8 v := by
  have h := (changed_store8 (nt := nt) (d := d) hnw v).1
  rw [List.append_nil, entries_span8 hnw hal] at h
  exact h

/-- Both posts of an effect tree hold at once. -/
theorem allS_and {P Q : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop} :
    ∀ (e : Effects) (rs ws : List (Std.Rco Kraken.AddressBound)), AllS P e rs ws → AllS Q e rs ws →
      AllS (fun st rs ws ↦ P st rs ws ∧ Q st rs ws) e rs ws
  | .done _, _, _, h, h' => ⟨h, h'⟩
  | @Kraken.Effects.undefined _ _ _ cont, rs, ws, h, h' => fun v ↦ allS_and (cont v) rs ws (h v) (h' v)
  | .require_read_access _ cont, _, ws, h, h' => allS_and (cont ()) _ ws h h'
  | .require_write_access _ cont, rs, _, h, h' => allS_and (cont ()) rs _ h h'
  | .require_exec_access _ cont, rs, ws, h, h' => allS_and (cont ()) rs ws h h'
  | .unimplemented _, _, _, h, _ => h.elim
  | .gp_unaligned .., _, _, h, _ => h.elim
  | .divide_error, _, _, h, _ => h.elim
  | .invalid_opcode, _, _, h, _ => h.elim
  | .unaligned_sp _, _, _, h, _ => h.elim
  | .nonmem_load .., _, _, h, _ => h.elim
  | .nonmem_store .., _, _, h, _ => h.elim
  | .nonmem_rmw .., _, _, h, _ => h.elim

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **An instruction with one end moves there**, with its spans' entries. -/
theorem moves_instr {tb : BitVec 64} {g : G} {l st : MachineState} {m : DataMem}
    {W : List (Std.Rco Kraken.AddressBound)} {cs : List Ent} (hl : ¬ lib l.pc)
    (hS : stepS Host.exe (view l m) fun st' _ ws ↦ st' = st ∧ ws = W)
    (hc : Changed (ntAt l.pc) m st.data.dmem W cs) :
    Moves (arch lib Call Spawn) tb g (l, m) g
      (st, (if sfAt l.pc then [fenceEnt] else []) ++ entriesOf (ntAt l.pc) W st.data.dmem ++ cs) := by
  refine ⟨.inr ⟨hl, stepS.mono (fun _ _ _ _ _ _ ↦ trivial) hS⟩, fun P hP ↦ ?_⟩
  obtain ⟨h, -⟩ | ⟨-, h⟩ := hP
  · exact absurd h hl
  obtain ⟨st', rs, ws, ⟨hP', rfl, rfl⟩, -⟩ := AllS.leaf _ _ _ (allS_and _ _ _ h hS)
  exact hP' cs hc

/-- **A library call whose every guarantee holds of one end moves there**, with no entries when that end's memory
is the view. -/
theorem moves_lib {tb : BitVec 64} {g g' : G} {l st : MachineState} {m : DataMem} (hl : lib l.pc)
    (hc : Call.call tb g (view l m) fun _ _ ↦ True) (hret : ∀ P, Call.call tb g (view l m) P → P g' st)
    (hm : st.data.dmem = m) : Moves (arch lib Call Spawn) tb g (l, m) g' (st, []) := by
  refine ⟨.inl ⟨hl, Call.mono _ _ _ _ _ (fun _ _ _ _ _ ↦ trivial) hc⟩, fun P hP ↦ ?_⟩
  obtain ⟨-, h⟩ | ⟨h, -⟩ := hP
  · exact hret _ h [] ⟨hm.symm, List.nodup_nil, fun e he ↦ by cases he⟩
  · exact absurd hl h

/-- **A plain step at no place of the library**: its entries join the buffer as one group. -/
theorem exec_nolib {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} {l : MachineState}
    {es : List Ent} (ht : S.thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hns : t.st.pc ≠ Kraken.label! "syscall") (hd : ¬ FlushAt Host.exe t.st)
    (hm : Moves (arch lib Call Spawn) t.tb S.lib (t.st, S.view (arch lib Call Spawn) i) S.lib (l, es))
    (hne : es ≠ []) :
    Step (arch lib Call Spawn) i S (S.set i { t with st := l } S.mem (S.buf i ++ [es]) S.lib) := by
  have h := Step.exec (A := arch lib Call Spawn) (g := S.lib) ht hr (by simp [arch, hns]) (by simp [arch, hns])
    trivial (fun h ↦ h.elim hd hns) hm (fun _ _ _ _ ⟨_, _, _, h1, h2⟩ ↦ h2 h1)
  rw [Lift.landed_nolib hl, Lift.held_nolib hl, ite_eq_right_iff.mpr (fun h' ↦ absurd (List.isEmpty_iff.mp h') hne)] at h
  exact h

/-- **A library call with no entries**, that takes no region from the library: its state moves, nothing else. -/
theorem exec_lib {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} {l : MachineState} {g' : G}
    (ht : S.thr i = some t) (hr : t.mode = .run) (hns : t.st.pc ≠ Kraken.label! "syscall")
    (hd : ¬ FlushAt Host.exe t.st)
    (hm : Moves (arch lib Call Spawn) t.tb S.lib (t.st, S.view (arch lib Call Spawn) i) g' (l, []))
    (hg : ∀ j, j ≠ i → ∀ e ∈ (S.buf j).flatten, ¬ (arch lib Call Spawn).gives S.lib g' e) :
    Step (arch lib Call Spawn) i S (S.set i { t with st := l } S.mem (S.buf i) g') := by
  have h := Step.exec (A := arch lib Call Spawn) ht hr (by simp [arch, hns]) (by simp [arch, hns])
    trivial (fun h ↦ h.elim hd hns) hm hg
  exact h

end

end ProverAsm.Threads.Example
