import ProverX64V3Clmul.Runtime.Threads.Design.X64
import Elf.X64.Sym.AccFrame

/-!
# Steps with their spans (`stepS`), and their entries

The x86-64 thread model (`Design/X64.lean`) reads what a step wrote off its effect tree (`AllS`, `stepS`). Here:

- `AllS.mono`, `AllS.leaf`: a weaker post, and an end that every post holds at;
- `stepS_of_step1Acc`: a step whose accesses are in `Rd` and `Wr` is a `stepS` whose write spans hold only bytes of
  `Wr`;
- `changed_of`: a step that changes only bytes of its write spans and of a list `wl` has entries that turn the memory
  it saw into the one it ended with (`Changed`); `view_entries`: so they do.
-/

namespace ProverAsm.Threads.X64

open NativeRustcX64

/-! ## Ends of an effect tree -/

theorem AllS.mono {P Q : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop}
    (hPQ : ∀ st rs ws, P st rs ws → Q st rs ws) :
    ∀ (e : Effects) (rs ws : List (Std.Rco Kraken.AddressBound)), AllS P e rs ws → AllS Q e rs ws
  | .done a, rs, ws, h => hPQ a rs ws h
  | @Kraken.Effects.undefined _ _ _ cont, rs, ws, h => fun v ↦ AllS.mono hPQ (cont v) rs ws (h v)
  | .require_read_access _ cont, _, ws, h => AllS.mono hPQ (cont ()) _ ws h
  | .require_write_access _ cont, rs, _, h => AllS.mono hPQ (cont ()) rs _ h
  | .require_exec_access _ cont, rs, ws, h => AllS.mono hPQ (cont ()) rs ws h
  | .unimplemented _, _, _, h => h.elim
  | .gp_unaligned .., _, _, h => h.elim
  | .divide_error, _, _, h => h.elim
  | .invalid_opcode, _, _, h => h.elim
  | .unaligned_sp _, _, _, h => h.elim
  | .nonmem_load .., _, _, h => h.elim
  | .nonmem_store .., _, _, h => h.elim
  | .nonmem_rmw .., _, _, h => h.elim

/-- **An end of a tree that holds a post**, at which every post the tree holds holds. -/
theorem AllS.leaf {P : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop} :
    ∀ (e : Effects) (rs ws : List (Std.Rco Kraken.AddressBound)), AllS P e rs ws →
      ∃ st rs' ws', P st rs' ws' ∧ ∀ Q, AllS Q e rs ws → Q st rs' ws'
  | .done a, rs, ws, h => ⟨a, rs, ws, h, fun _ h' ↦ h'⟩
  | @Kraken.Effects.undefined _ α inst cont, rs, ws, h => by
    obtain ⟨st, rs', ws', hp, hall⟩ := AllS.leaf (cont (inst.from_hash 0)) rs ws (h _)
    exact ⟨st, rs', ws', hp, fun Q h' ↦ hall Q (h' _)⟩
  | .require_read_access sp cont, rs, ws, h => by
    obtain ⟨st, rs', ws', hp, hall⟩ := AllS.leaf (cont ()) _ ws h
    exact ⟨st, rs', ws', hp, fun Q h' ↦ hall Q h'⟩
  | .require_write_access sp cont, rs, ws, h => by
    obtain ⟨st, rs', ws', hp, hall⟩ := AllS.leaf (cont ()) rs _ h
    exact ⟨st, rs', ws', hp, fun Q h' ↦ hall Q h'⟩
  | .require_exec_access _ cont, rs, ws, h => by
    obtain ⟨st, rs', ws', hp, hall⟩ := AllS.leaf (cont ()) rs ws h
    exact ⟨st, rs', ws', hp, fun Q h' ↦ hall Q h'⟩
  | .unimplemented _, _, _, h => h.elim
  | .gp_unaligned .., _, _, h => h.elim
  | .divide_error, _, _, h => h.elim
  | .invalid_opcode, _, _, h => h.elim
  | .unaligned_sp _, _, _, h => h.elim
  | .nonmem_load .., _, _, h => h.elim
  | .nonmem_store .., _, _, h => h.elim
  | .nonmem_rmw .., _, _, h => h.elim

theorem stepS.mono [Host] {s : MachineState}
    {P Q : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop}
    (hPQ : ∀ st rs ws, P st rs ws → Q st rs ws) (h : stepS Host.exe s P) : stepS Host.exe s Q :=
  AllS.mono hPQ _ _ _ h

/-! ## From the checked step -/

theorem allS_of_allAcc {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} :
    ∀ (e : Effects) (rs ws : List (Std.Rco Kraken.AddressBound)), (∀ sp ∈ ws, Sym.SpanOk Wr sp) →
      e.AllAcc Rd Wr P → AllS (fun st _ ws' ↦ P st ∧ ∀ sp ∈ ws', Sym.SpanOk Wr sp) e rs ws
  | .done a, _, _, hw, h => ⟨h, hw⟩
  | @Kraken.Effects.undefined _ _ _ cont, rs, ws, hw, h => fun v ↦ allS_of_allAcc (cont v) rs ws hw (h v)
  | .require_read_access _ cont, rs, ws, hw, h => allS_of_allAcc (cont ()) _ ws hw h.2
  | .require_write_access sp cont, rs, ws, hw, h => allS_of_allAcc (cont ()) rs _ (fun sp' hsp ↦ by
      rcases List.mem_append.mp hsp with hsp | hsp
      · exact hw sp' hsp
      · simp only [List.mem_singleton] at hsp; subst hsp; exact h.1) h.2
  | .require_exec_access _ cont, rs, ws, hw, h => allS_of_allAcc (cont ()) rs ws hw h
  | .unimplemented _, _, _, _, h => h.elim
  | .gp_unaligned .., _, _, _, h => h.elim
  | .divide_error, _, _, _, h => h.elim
  | .invalid_opcode, _, _, _, h => h.elim
  | .unaligned_sp _, _, _, _, h => h.elim
  | .nonmem_load .., _, _, _, h => h.elim
  | .nonmem_store .., _, _, _, h => h.elim
  | .nonmem_rmw .., _, _, _, h => h.elim

/-- **A checked step is a step with its spans**, its write spans holding only bytes of `Wr`. -/
theorem stepS_of_step1Acc [Host] {Rd Wr : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (h : Sym.step1Acc Rd Wr Host.exe s P) :
    stepS Host.exe s fun st _ ws ↦ P st ∧ ∀ sp ∈ ws, Sym.SpanOk Wr sp :=
  allS_of_allAcc _ [] [] (fun _ h ↦ by cases h) h

/-! ## Entries -/

/-- An address of a span is in it. -/
theorem mem_addrs {sp : Std.Rco Kraken.AddressBound} {a : BitVec 64} (h : a ∈ addrs sp) :
    sp.lower.val ≤ a.toNat ∧ a.toNat < sp.upper.val := by
  unfold addrs at h
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  have := sp.upper.isLt
  have e : UInt64.size = 2 ^ 64 := rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- One byte reaching memory. -/
def put (m : DataMem) (x : BitVec 64 × Option UInt8) : DataMem :=
  match x.2 with | some b => m.insert x.1 b | none => m.erase x.1

theorem apply_eq (m : DataMem) (e : Ent) : Ent.apply m e = e.bytes.foldl put m := rfl

theorem foldl_apply (m : DataMem) (es : List Ent) :
    es.foldl Ent.apply m = (es.flatMap Ent.bytes).foldl put m := by
  induction es generalizing m with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih, apply_eq]

theorem get_put (m : DataMem) (x : BitVec 64 × Option UInt8) (q : BitVec 64) :
    (put m x).get? q = if x.1 = q then x.2 else m.get? q := by
  unfold put
  rcases x with ⟨a, _ | b⟩ <;>
    simp [Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_erase, beq_iff_eq]

/-- **Bytes whose values are those of `m'` land them**, in any order. -/
theorem get_foldl_put {m' : DataMem} (q : BitVec 64) :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), (∀ x ∈ bs, x.2 = m'.get? x.1) →
      (bs.foldl put m).get? q = if q ∈ bs.map Prod.fst then m'.get? q else m.get? q
  | [], m, _ => by simp
  | x :: bs, m, h => by
    rw [List.foldl_cons, get_foldl_put q bs _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy), get_put]
    have hx := h x (List.mem_cons_self ..)
    by_cases h1 : q ∈ bs.map Prod.fst
    · simp [h1]
    · by_cases h2 : x.1 = q
      · subst h2; simp [hx]
      · simp [h1, h2, Ne.symm h2]

/-- Single-byte entries name their bytes. -/
theorem fst_singletons (nt : Bool) (f : BitVec 64 → Option UInt8) (l : List (BitVec 64)) :
    ((l.map fun a ↦ (⟨[(a, f a)], nt, false⟩ : Ent)).flatMap Ent.bytes).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]; rfl

theorem entries_bytes_fst (nt : Bool) (ws : List (Std.Rco Kraken.AddressBound)) (m' : DataMem) :
    ((entriesOf nt ws m').flatMap Ent.bytes).map Prod.fst = ws.flatMap addrs := by
  unfold entriesOf
  induction ws with
  | nil => rfl
  | cons sp ws ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.map_append, ih]
    split
    · simp [List.map_map, Function.comp_def]
    · rw [fst_singletons]

theorem entries_bytes_val (nt : Bool) (ws : List (Std.Rco Kraken.AddressBound)) (m' : DataMem) :
    ∀ x ∈ (entriesOf nt ws m').flatMap Ent.bytes, x.2 = m'.get? x.1 := by
  intro x hx
  unfold entriesOf at hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨e, ⟨sp, -, he⟩, hx⟩ := hx
  split at he
  · simp only [List.mem_singleton] at he; subst he
    simp only [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; rfl
  · simp only [List.mem_map] at he; obtain ⟨a, -, rfl⟩ := he
    simp only [List.mem_singleton] at hx; subst hx; rfl

theorem entries_nt (nt : Bool) (ws : List (Std.Rco Kraken.AddressBound)) (m : DataMem) :
    ∀ e ∈ entriesOf nt ws m, e.nt = nt := by
  intro e he
  unfold entriesOf at he
  simp only [List.mem_flatMap] at he
  obtain ⟨sp, -, he⟩ := he
  split at he
  · simp only [List.mem_singleton] at he; subst he; rfl
  · simp only [List.mem_map] at he; obtain ⟨a, -, rfl⟩ := he; rfl

open Classical in
/-- **A step that changes only bytes of its write spans and of `wl` has its entries** (`Changed`). -/
theorem changed_of (nt : Bool) {m m' : DataMem} {ws : List (Std.Rco Kraken.AddressBound)} {wl : List (BitVec 64)}
    (h : ∀ a, (∀ sp ∈ ws, a ∉ addrs sp) → m.get? a ≠ m'.get? a → a ∈ wl) : ∃ cs, Changed nt m m' ws cs := by
  let sel := wl.filter fun a ↦ decide ((∀ sp ∈ ws, a ∉ addrs sp) ∧ m.get? a ≠ m'.get? a)
  refine ⟨sel.map fun a ↦ ⟨[(a, m'.get? a)], nt, false⟩, ?_, fun e he ↦ ?_⟩
  · apply Std.ExtHashMap.ext_getElem?
    intro q
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, foldl_apply,
      get_foldl_put q _ _ fun x hx ↦ ?_]
    · split
      · rfl
      · rename_i hq
        refine Classical.byContradiction fun hne ↦ hq ?_
        rw [List.flatMap_append, List.map_append, entries_bytes_fst]
        by_cases hs : ∃ sp ∈ ws, q ∈ addrs sp
        · obtain ⟨sp, hsp, hq⟩ := hs
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨sp, hsp, hq⟩)
        · have hns : ∀ sp ∈ ws, q ∉ addrs sp := fun sp hsp hq ↦ hs ⟨sp, hsp, hq⟩
          refine List.mem_append_right _ ?_
          rw [fst_singletons]
          simp only [sel, List.mem_filter, decide_eq_true_eq]
          exact ⟨h q hns (hne), hns, hne⟩
    · rw [List.flatMap_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact entries_bytes_val nt ws m' x hx
      · simp only [List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨a, -, rfl⟩, hx⟩ := hx
        simp only [List.mem_singleton] at hx; subst hx; rfl
  · simp only [List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    simp only [sel, List.mem_filter, decide_eq_true_eq] at ha
    exact ⟨a, rfl, ha.2.1, ha.2.2⟩

/-- The list `l` without repeats. -/
def nub : List (BitVec 64) → List (BitVec 64)
  | [] => []
  | a :: l => if a ∈ l then nub l else a :: nub l

theorem mem_nub {a : BitVec 64} : ∀ {l : List (BitVec 64)}, a ∈ nub l ↔ a ∈ l
  | [] => by simp [nub]
  | b :: l => by
    unfold nub
    split
    · rename_i hb
      rw [mem_nub, List.mem_cons]
      exact ⟨.inr, fun h ↦ h.elim (fun e ↦ e ▸ hb) id⟩
    · rw [List.mem_cons, mem_nub, List.mem_cons]

theorem nodup_nub : ∀ l : List (BitVec 64), (nub l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
    unfold nub
    split
    · exact nodup_nub l
    · rename_i hb
      exact List.nodup_cons.mpr ⟨fun h ↦ hb (mem_nub.mp h), nodup_nub l⟩

open Classical in
/-- **A library call that changes only bytes of `wl` has its entries** (`LibEntries`), one per changed byte. -/
theorem libEntries_of {m m' : DataMem} {W : BitVec 64 → Prop} {wl : List (BitVec 64)} {fd : Bool}
    (h : ∀ a, m.get? a ≠ m'.get? a → a ∈ wl) : ∃ es, LibEntries m m' W fd es := by
  let sel := nub (wl.filter fun a ↦ decide (m.get? a ≠ m'.get? a))
  have hsel : ∀ a, a ∈ sel ↔ m.get? a ≠ m'.get? a := fun a ↦ by
    simp only [sel, mem_nub, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hne ↦ ⟨h a hne, hne⟩⟩
  refine ⟨sel.map fun a ↦ ⟨[(a, m'.get? a)], false, false⟩, ?_, ?_, fun e he ↦ ?_⟩
  · apply Std.ExtHashMap.ext_getElem?
    intro q
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, foldl_apply,
      get_foldl_put q _ _ fun x hx ↦ ?_, fst_singletons]
    · split
      · rfl
      · rename_i hq
        exact Classical.byContradiction fun hne ↦ hq ((hsel q).mpr hne)
    · simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, ⟨a, -, rfl⟩, hx⟩ := hx
      simp only [List.mem_singleton] at hx; subst hx; rfl
  · have e := fst_singletons false (fun a ↦ m'.get? a) sel
    rw [List.map_flatMap] at e
    rw [e]
    exact nodup_nub _
  · simp only [List.mem_map] at he
    obtain ⟨a, ha, rfl⟩ := he
    exact ⟨a, _, false, rfl, .inr ((hsel a).mp ha)⟩

/-- **The entries land the end memory**, the `sfence` marker included. -/
theorem view_entries {nt : Bool} {m m' : DataMem} {ws : List (Std.Rco Kraken.AddressBound)} {cs : List Ent}
    (h : Changed nt m m' ws cs) (f : Bool) :
    ((if f then [fenceEnt] else []) ++ entriesOf nt ws m' ++ cs).foldl Ent.apply m = m' := by
  rw [List.append_assoc, List.foldl_append]
  cases f
  · exact h.1
  · exact h.1

end ProverAsm.Threads.X64
