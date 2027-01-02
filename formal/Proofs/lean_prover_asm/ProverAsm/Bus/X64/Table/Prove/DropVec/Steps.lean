module

public import ProverAsm.Bus.X64.Table.Prove.DropVec
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.Table.Prove.DropVec.Walks
import all ProverAsm.Bus.X64.Table.Prove.DropVec.Walks
import ProverX64V3Clmul.DropGlue.RowSet.Exec
import ProverX64V3Clmul.Shim.Drop.Compiled.Spec
import ProverX64V3Clmul.Runtime.Ghost.Rt
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The drop of the `Vec` of tables meets its contract

The code frees, for each table: its linear part, the right side of each group, the groups' buffer, the columns read, its state; and last the tables' buffer. That is the order of `TableBufs.blocks`; `Ptrs.tabs`
has the tables' buffer first.

- `Inv`: the run with the first `i` tables and the blocks `d` freed. `go`: a walk of the drop's code, which writes nothing. `free_one`: a call of `free`.
- `lin_step`, `groups_step`, `right_loop`, `buf_step`, `used_step`, `state_step`: the parts of a table. `tables_loop`: all tables. `last_step`: the end.
- `tableVecDrop_spec`: the contract.
-/

namespace ProverAsm.Bus.X64.Table.Prove.DropVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Model.Table ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Shim.Drop ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Bus.TableSumcheckTableVec (code jumpTargets)

set_option Elab.async false
set_option linter.unusedSectionVars false

/-! ## The blocks -/

/-- A block, if it has bytes. -/
abbrev opt (x : Blk) : List Blk := [x].filter fun r ↦ 0 < r.2

/-- The right sides. -/
abbrev sides (l : List (BitVec 64 × Nat)) : List Blk := (l.map fun r : BitVec 64 × Nat ↦ (r.1, 32 * r.2)).filter fun r ↦ 0 < r.2

/-- The blocks of a table, in their parts. -/
theorem blocks_parts (b : TableBufs) : b.blocks = opt (b.lin.1, 32 * b.lin.2) ++ sides b.rights ++ opt (b.groups.1, 32 * b.groups.2) ++ opt (b.used.1, 8 * b.used.2) ++
    ((b.state.toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r ↦ 0 < r.2) := by
  unfold TableBufs.blocks
  simp only [opt, sides, ← List.filter_append, List.append_assoc, List.cons_append, List.nil_append]

/-- All blocks, in the order in which the code frees them. -/
abbrev allB (P : Ptrs) : List Blk := P.bufs.flatMap TableBufs.blocks ++ [(P.tables, 6 * tableBytes)]

theorem allB_perm (P : Ptrs) : (allB P).Perm P.tabs := List.perm_append_comm

theorem opt_zero {p : BitVec 64} {s n : Nat} (h : n = 0) : opt (p, s * n) = [] := by subst h; rfl

theorem opt_pos {p : BitVec 64} {s n : Nat} (hs : 0 < s) (h : n ≠ 0) : opt (p, s * n) = [(p, s * n)] := by
  have : 0 < s * n := Nat.mul_pos hs (Nat.pos_of_ne_zero h)
  simp [opt, this]

/-- The test of a capacity. -/
theorem test_zero {n : Nat} (h : n < 2 ^ 64) : CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = decide (n = 0) := by
  rw [eq64, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact ⟨fun hx ↦ by rw [← ofNat_word h, hx]; rfl, fun hx ↦ hx ▸ rfl⟩

/-- The signed test of a capacity below `2 ^ 63`. -/
theorem test_neg {n : Nat} (h : n < 2 ^ 63) : ((!((BitVec.ofNat 64 n).msb == CmpOp.subV.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0))) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0)) = decide (n = 0) := by
  have h1 : (BitVec.ofNat 64 n).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by omega)
  have h2 : CmpOp.subV.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = false := by
    show ((BitVec.ofNat 64 n - 0#64).toInt != (BitVec.ofNat 64 n).toInt - (0#64 : BitVec 64).toInt) = false
    rw [BitVec.sub_zero, BitVec.toInt_zero, Int.sub_zero, bne_self_eq_false]
  rw [h1, h2, test_zero (by omega)]
  rfl

theorem off_off (p : BitVec 64) (a b : Nat) : off (off p a) b = off p (a + b) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sides_snoc (l : List (BitVec 64 × Nat)) (x : BitVec 64 × Nat) : sides (l ++ [x]) = sides l ++ opt (x.1, 32 * x.2) := by
  simp only [sides, opt, List.map_append, List.filter_append, List.map_cons, List.map_nil]

theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Two values of the same word. -/
theorem usizeAt_inj {d : DataMem} {a : BitVec 64} {v w : Nat} (h : UsizeAt d a v) (h' : UsizeAt d a w) : v = w := (wordAt_of_usizeAt h).2.symm.trans (wordAt_of_usizeAt h').2

/-- A mapped word has a value. -/
theorem byteWord_of_mapped {d : DataMem} {a : BitVec 64} (h : ∀ j < 8, (d.get? (a + BitVec.ofNat 64 j)).isSome) : ∃ v, ByteWord d a 8 v :=
  ⟨_, .ofNat (x := ProverAsm.Runtime.wordOf d a 8) ⟨h, rfl⟩⟩

/-! ## The run -/

/-- The ghosts of a template. -/
abbrev gd (m0 : MachineData) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then stackBelow m0 80 else vs.getD (j - 19) 0

/-- `free`'s address. -/
abbrev freeA [Kraken.Labels] : BitVec 64 := (Kraken.Labels.label! "free").toBitVec

section
variable [Host] {rt : Runtime} {S Sf k i : Nat} {σ : RtState} {all : List Blk} {m0 mp : MachineData} {T : BitVec 64} {d r objs : List Blk} {st : MachineState} {R : MachineState → Prop}

/-- The locals: the tables' address, that of the `Vec`, the number of tables. -/
structure Loc3 (T : BitVec 64) (m0 m : MachineData) : Prop where
  tables : ByteWord m.dmem (stackBelow m0 80 + BitVec.ofNat 64 8) 8 T
  vec : ByteWord m.dmem (stackBelow m0 80 + BitVec.ofNat 64 16) 8 (reg m0 .rdi)
  six : ByteWord m.dmem (stackBelow m0 80 + BitVec.ofNat 64 24) 8 6#64

/-- **The run**, the blocks `d` freed, in table `i`. -/
structure Inv (rt : Runtime) (S : Nat) (σ : RtState) (all : List Blk) (m0 mp : MachineData) (T : BitVec 64) (i : Nat) (d : List Blk) (st : MachineState) : Prop where
  tail : Tail dF rt S σ all m0 mp d st
  rbp : reg st.data .rbp = freeA
  r13 : reg st.data .r13 = BitVec.ofNat 64 i
  loc : Loc3 T m0 st.data

theorem base8 : stackBelow m0 80 + BitVec.ofInt 64 8 = rspOf m0 - BitVec.ofNat 64 72 := frm8 (F := dF)

/-- The leaf writes nothing. -/
def quiet (lf : Leaf) : Bool := decide (lf.S.mem = []) && decide (lf.S.reg .rsp = some (.ptr 0 8))

/-- **A walk that writes nothing**, from a template with the frame and the regions `x`. -/
theorem walk_tail (B : Tail dF rt S σ all m0 mp d st) (hp : Placed code k) {A : Cut2} {vs : List (BitVec 64)} {cuts : List Nat} {lv : List Leaf} (hw : run code jumpTargets cuts A.i A.S = some lv) {x : List Blk}
    (hA : A.regions (gd m0 vs) = frm dF m0 :: x) (V : Pre dF rt S σ objs all m0) (P : Pushed dF rt S σ m0 mp) (hx : ∀ y ∈ x, (Mapped st.data.dmem y.1 y.2 ∧ NoWrap y.1 y.2) ∧ Apart (stackBelow m0 80) 88 y.1 y.2)
    (hxp : x.Pairwise fun e e' ↦ Apart e.1 e.2 e'.1 e'.2) (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)} (hAr : A.regs = (.rsp, .ptr 0 8) :: rg)
    (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gd m0 vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gd m0 vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gd m0 vs) st.data))) A.words)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gd m0 vs) st.data) = (A.envAt k (gd m0 vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hl : A.labels = []) (hv : A.vregs = []) (hb : A.bounds = [])
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gd m0 vs) st.data) k) lv) (hq : lv.all quiet = true)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (gd m0 vs) st.data) k st' → Tail dF rt S σ all m0 mp d st' → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  have hwf : (A.envAt k (gd m0 vs) st.data).WF := by
    refine wf_ro (wf_of_list (fun y hy ↦ ?_) ?_)
    · rw [hA] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨V.frm_mapped (B.kept P), V.frm_noWrap⟩
      · exact (hx y hy).1
    · rw [hA]
      exact List.pairwise_cons.mpr ⟨fun y hy ↦ (hx y hy).2, hxp⟩
  have hb0 : (A.envAt k (gd m0 vs) st.data).base 0 = stackBelow m0 80 := by
    show (((A.regions (gd m0 vs))[0]?).map (·.1)).getD 0 = _
    rw [hA]
    rfl
  have hm : Match (A.envAt k (gd m0 vs) st.data) A.S st.data := by
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ by rw [hl] at hp; cases hp) (fun p hp ↦ mem_of_allOf hal hp) (fun p hp ↦ by rw [hv] at hp; cases hp) fun p hp ↦ by rw [hb] at hp; cases hp
    · rw [hAr] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · show _ = (A.envAt k (gd m0 vs) st.data).base 0 + BitVec.ofInt 64 8
        rw [hb0, base8]
        exact B.rsp
      · exact mem_of_allOf hregs hp
    · have := mem_of_allOf hwords hw j hj
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hrsp : A.S.reg .rsp = some (.ptr 0 8) := by
    unfold Cut2.S
    rw [hAr]
    rfl
  refine walk_step hp hw hpc hwf.toWFRo hm hret (Reaches.refl _) (allOf_of_forall fun lf hlf st' hl' _ ↦ ?_)
  have h := List.all_eq_true.mp hq lf hlf
  simp only [quiet, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : st'.data.dmem = st.data.dmem := hl'.1.dmem_eq hwf h.1
  exact mem_of_allOf cont hlf st' hl' (B.keep ((hl'.1.regs _ _ h.2).trans (hm.regs _ _ hrsp).symm) hd (hl'.1.df.trans hm.df.symm)) hd

/-- The sites of `free`: the call reads RBP. -/
def CallOk (c : Nat) : Bool := match exec ((code.drop c).take 1) (init [88] [(.rsp, .ptr 0 8), (.rbp, .label "free")]) with
  | some (S', .call l) => decide (l = "free") && decide (S'.mem = [⟨0, 0, 8, .retAddr⟩]) && decide (S'.reg .rsp = some (.ptr 0 0)) && keeps (init [88] [(.rsp, .ptr 0 8), (.rbp, .label "free")]) S' &&
      decide (S'.reg .rdi = some (.reg .rdi))
  | _ => false

theorem callOk : ∀ c ∈ [30, 47, 54, 59, 64], CallOk c = true := by decide +kernel

theorem code_len : code.length = 88 := by decide +kernel



/-- **A call of `free`** on the next block. -/
theorem free_one (V : Pre dF rt S σ objs all m0) (P : Pushed dF rt S σ m0 mp) (hp : Placed code k) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (I : Inv rt S σ all m0 mp T i d st) {c : Nat} (hc : c ∈ [30, 47, 54, 59, 64])
    (hpc : st.pc = Host.addrOf (k + c)) {b : Blk} (hdi : reg st.data .rdi = b.1) (hall : d ++ b :: r = all)
    (cont : ∀ st3, Inv rt S σ all m0 mp T i (d ++ [b]) st3 → st3.pc = Host.addrOf (k + (c + 1)) → (∀ r, calleeSaved r = true → reg st3.data r = reg st.data r) → Eventually (step1 Host.exe) R st3) :
    Eventually (step1 Host.exe) R st := by
  have h := callOk c hc
  have hc88 : c < 88 := (by decide : ∀ c ∈ [30, 47, 54, 59, 64], c < 88) c hc
  have hlen : ((code.drop c).take 1).length = 1 := by rw [List.length_take, List.length_drop, code_len]; omega
  unfold CallOk at h
  split at h
  swap
  · cases h
  rename_i S' l hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hwf : (Env.ofMachine st.data [frm dF m0] (fun _ ↦ 0) (Host.addrOf (k + c + ((code.drop c).take 1).length)).toBitVec).WF :=
    wf_of_list (fun y hy ↦ by rw [List.mem_singleton.mp hy]; exact ⟨V.frm_mapped (I.tail.kept P), V.frm_noWrap⟩) (List.pairwise_singleton _ _)
  refine I.tail.call V P hSf hfree ((show ((code.drop c).take 1).IsInfixAt code c from List.take_prefix _ _).trans hp.1 (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.one_pos))) hx hwf rfl
    (match_ofMachine ⟨rfl, trivial⟩ ⟨I.tail.rsp.trans (base8 (m0 := m0)).symm, I.rbp, trivial⟩ trivial trivial trivial) rfl rfl h1 h2 h3 h4 hdi hpc (r := r) ⟨[], by rw [List.append_nil]; exact hall⟩
    fun st3 B3 hpc3 hsv hloc ↦ cont st3 ⟨B3, (hsv .rbp rfl).trans I.rbp, (hsv .r13 rfl).trans I.r13, ?_⟩ (by rw [hpc3, hlen, Nat.add_assoc]) hsv
  have key : ∀ (o : Nat) (v : BitVec 64), 8 ≤ o → o + 8 ≤ 32 → ByteWord st.data.dmem (stackBelow m0 80 + BitVec.ofNat 64 o) 8 v → ByteWord st3.data.dmem (stackBelow m0 80 + BitVec.ofNat 64 o) 8 v := fun o v h1 h2 hw j hj ↦ by
    refine (hloc _ ?_).trans (hw j hj)
    have e : stackBelow m0 80 + BitVec.ofNat 64 o + BitVec.ofNat 64 j = rspOf m0 - BitVec.ofNat 64 72 + BitVec.ofNat 64 (o - 8 + j) := by
      rw [← base8, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [e]
    exact inRange_lt' (show o - 8 + j < 24 by omega)
  exact ⟨key 8 _ (by decide) (by decide) I.loc.tables, key 16 _ (by decide) (by decide) I.loc.vec, key 24 _ (by decide) (by decide) I.loc.six⟩

/-! ## A table -/

section
variable {a : TableArgs} {Pt : Ptrs} {rows : Nat → Nat} {ts : List Table}

/-- What a table's steps have of the entry. -/
structure TabIn (k Sf : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (objs : List Blk) (a : TableArgs) (Pt : Ptrs) (rows : Nat → Nat) (ts : List Table) (m0 mp : MachineData) : Prop where
  V : Pre dF rt S σ objs (allB Pt) m0
  P : Pushed dF rt S σ m0 mp
  hp : Placed code k
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  len : ts.length = 6
  tabs : TablesAt m0.dmem Pt.tables a Pt.bufs rows ts

variable (Q : TabIn k Sf rt S σ objs a Pt rows ts m0 mp)
include Q

/-- **A word of a block that is not freed yet**, as at the entry. -/
theorem word_now (B : Tail dF rt S σ (allB Pt) m0 mp d st) {b : Blk} (hall : d ++ r = allB Pt) (hb : b ∈ r) {o v : Nat} (ho : o + 8 ≤ b.2) (h : UsizeAt m0.dmem (off b.1 o) v) :
    ByteWord st.data.dmem (off b.1 o) 8 (BitVec.ofNat 64 v) := by
  have hm : b ∈ allB Pt := hall ▸ List.mem_append_right _ hb
  have hn : b ∉ d := notin_of_pfx ⟨[], by rw [List.append_nil]; exact hall⟩ Q.V.nodup hb
  refine .ofNat (wordAt_of_usizeAt (usize_keep h fun j hj ↦ B.get_blk Q.V Q.P hm hn ?_))
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by omega)

/-- **A part of a block that is not freed yet**, as a region of a template. -/
theorem area_now (B : Tail dF rt S σ (allB Pt) m0 mp d st) {b : Blk} (hall : d ++ r = allB Pt) (hb : b ∈ r) {o n : Nat} (ho : o + n ≤ b.2) (h0 : 0 < n) :
    (Mapped st.data.dmem (off b.1 o) n ∧ NoWrap (off b.1 o) n) ∧ Apart (stackBelow m0 80) 88 (off b.1 o) n := by
  have hm : b ∈ allB Pt := hall ▸ List.mem_append_right _ hb
  exact Q.V.area_blk (B.kept Q.P) hm (notin_of_pfx ⟨[], by rw [List.append_nil]; exact hall⟩ Q.V.nodup hb) (within_add (Q.V.blk hm).2.2 ho h0) h0

/-- The blocks are small. -/
theorem small {b : Blk} (hb : b ∈ allB Pt) : b.2 < 2 ^ 61 := Nat.lt_trans (Q.V.pre.2.2.1.2.2 b (Q.V.live b hb)).2.2.2.1 (by decide)

omit Q in
theorem rec_le (hi : i < 6) : tableBytes * i + tableBytes ≤ 6 * tableBytes := by
  rw [← Nat.mul_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hi

/-- The record of table `i`. -/
abbrev recP (Pt : Ptrs) (i : Nat) : BitVec 64 := off Pt.tables (tableBytes * i)

/-- The run at directive `c` in table `i`, whose record R14 has. -/
abbrev In (Pt : Ptrs) (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) (c i : Nat) (d : List Blk) (X : MachineData → Prop) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + c) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i d st ∧ reg st.data .r14 = recP Pt i ∧ X st.data

theorem last_mem {r : List Blk} (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)]) : (Pt.tables, 6 * tableBytes) ∈ r := by
  obtain ⟨r', rfl⟩ := hr
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **A word of the record** of table `i`. -/
theorem rec_word (B : Tail dF rt S σ (allB Pt) m0 mp d st) (hi : i < 6) (hall : d ++ r = allB Pt) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)]) {o v : Nat} (ho : o + 8 ≤ tableBytes)
    (h : UsizeAt m0.dmem (off (recP Pt i) o) v) : ByteWord st.data.dmem (recP Pt i + BitVec.ofNat 64 o) 8 (BitVec.ofNat 64 v) := by
  have e : off (recP Pt i) o = off Pt.tables (tableBytes * i + o) := by rw [recP, off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hT := rec_le hi
  rw [e] at h
  have := word_now Q B (b := (Pt.tables, 6 * tableBytes)) hall (last_mem Q hr) (by simp only; omega) h
  rwa [← e] at this

theorem rec_area (B : Tail dF rt S σ (allB Pt) m0 mp d st) (hi : i < 6) (hall : d ++ r = allB Pt) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)]) :
    ∀ y ∈ [(recP Pt i, 224)], (Mapped st.data.dmem y.1 y.2 ∧ NoWrap y.1 y.2) ∧ Apart (stackBelow m0 80) 88 y.1 y.2 := fun y hy ↦ by
  rw [List.mem_singleton.mp hy]
  have hT := rec_le hi
  exact area_now Q B (b := (Pt.tables, 6 * tableBytes)) (o := tableBytes * i) (n := 224) hall (last_mem Q hr) (by simp only; omega) (by decide)

/-- **The linear part** of table `i` (23 to 31). -/
theorem lin_step (hi : i < 6) {v : BitVec 64 × Nat} (h0 : UsizeAt m0.dmem (off (recP Pt i) 56) v.2) (h1 : UsizeAt m0.dmem (off (recP Pt i) 64) v.1.toNat) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st)
    (hpc : st.pc = Host.addrOf (k + 23)) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)]) (hall : d ++ (opt (v.1, 32 * v.2) ++ r) = allB Pt) :
    Eventually (step1 Host.exe) (In Pt k rt S σ m0 mp 31 i (d ++ opt (v.1, 32 * v.2)) fun _ ↦ True) st := by
  have hr' : ∃ r', opt (v.1, 32 * v.2) ++ r = r' ++ [(Pt.tables, 6 * tableBytes)] := by obtain ⟨r', rfl⟩ := hr; exact ⟨_, (List.append_assoc ..).symm⟩
  have w0 := rec_word Q I.tail hi hall hr' (by decide) h0
  have w1 := rec_word Q I.tail hi hall hr' (by decide) h1
  have hv : v.2 < 2 ^ 64 := h0.1
  have hT : tableBytes = 224 := rfl
  have ea : ∀ j < 6, BitVec.ofNat 64 j * BitVec.ofNat 64 224 = BitVec.ofNat 64 (tableBytes * j) := by decide
  have e14 : BinOp.add.apply .W64 Pt.tables (BinOp.mul.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 224)) = recP Pt i := by rw [add64, mul64, ea i hi]
  refine walk_tail (A := linT) (vs := [recP Pt i, Pt.tables, BitVec.ofNat 64 i, BitVec.ofNat 64 v.2, BitVec.ofNat 64 v.1.toNat]) (x := [(recP Pt i, 224)]) I.tail Q.hp wLin rfl Q.V Q.P (rec_area Q I.tail hi hall hr')
    (List.pairwise_singleton _ _) hpc rfl ⟨I.rbp, I.r13, trivial⟩ ⟨I.loc.tables, w0, w1, trivial⟩ ⟨e14.trans (add_ofInt_zero _).symm, trivial⟩ rfl rfl rfl ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ ?_, fun st1 hl1 B1 hd1 ↦ ?_, trivial⟩
  all_goals
    have hc := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 v.2) (BitVec.ofNat 64 0) = _ at hc
    rw [test_zero hv] at hc
  · have hz : v.2 = 0 := by simpa using hc
    refine .done _ ⟨hl1.2.2, ?_, (hl1.1.regs _ _ (show wLin.S0.reg .r14 = some (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 224))) by decide +kernel)).trans e14, trivial⟩
    rw [opt_zero hz, List.append_nil]
    exact ⟨B1, hl1.1.regs _ _ (show wLin.S0.reg .rbp = some (.label "free") by decide +kernel), hl1.1.regs _ _ (show wLin.S0.reg .r13 = some (.var 21) by decide +kernel),
      ⟨hd1 ▸ I.loc.tables, hd1 ▸ I.loc.vec, hd1 ▸ I.loc.six⟩⟩
  · have hz : v.2 ≠ 0 := by simpa using hc
    rw [opt_pos (by decide) hz] at hall ⊢
    have I1 : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st1 := ⟨B1, hl1.1.regs _ _ (show wLin.S1.reg .rbp = some (.label "free") by decide +kernel),
      hl1.1.regs _ _ (show wLin.S1.reg .r13 = some (.var 21) by decide +kernel), ⟨hd1 ▸ I.loc.tables, hd1 ▸ I.loc.vec, hd1 ▸ I.loc.six⟩⟩
    have hdi : reg st1.data .rdi = v.1 := (hl1.1.regs _ _ (show wLin.S1.reg .rdi = some (.var 23) by decide +kernel)).trans (by show BitVec.ofNat 64 v.1.toNat = v.1; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    have h14 : reg st1.data .r14 = recP Pt i := (hl1.1.regs _ _ (show wLin.S1.reg .r14 = some (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 224))) by decide +kernel)).trans e14
    exact free_one Q.V Q.P Q.hp Q.hfree Q.hSf I1 (c := 30) (by decide) hl1.2.2 (b := (v.1, 32 * v.2)) hdi hall fun st3 I3 hpc3 hsv ↦ .done _ ⟨hpc3, I3, (hsv .r14 rfl).trans h14, trivial⟩

omit Q in
theorem Inv.leaf (I : Inv rt S σ all m0 mp T i d st) {st1 : MachineState} (B : Tail dF rt S σ all m0 mp d st1) (hd : st1.data.dmem = st.data.dmem) (h1 : reg st1.data .rbp = freeA)
    (h2 : reg st1.data .r13 = BitVec.ofNat 64 i) : Inv rt S σ all m0 mp T i d st1 := ⟨B, h1, h2, ⟨hd ▸ I.loc.tables, hd ▸ I.loc.vec, hd ▸ I.loc.six⟩⟩

/-- **A block that the code may free**: the test went to `t` at capacity 0, and to the call at `c` else. -/
theorem opt_free {c t s n : Nat} {p : BitVec 64} (hs : 0 < s) (hc : c ∈ [30, 47, 54, 59, 64]) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st) (h14 : reg st.data .r14 = recP Pt i)
    (h : (n = 0 ∧ st.pc = Host.addrOf (k + t)) ∨ (n ≠ 0 ∧ st.pc = Host.addrOf (k + c) ∧ reg st.data .rdi = p)) (hall : d ++ (opt (p, s * n) ++ r) = allB Pt) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + t) ∨ st'.pc = Host.addrOf (k + (c + 1))) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i (d ++ opt (p, s * n)) st' ∧ reg st'.data .r14 = recP Pt i) st := by
  rcases h with ⟨hz, hpc⟩ | ⟨hz, hpc, hdi⟩
  · refine .done _ ⟨.inl hpc, ?_, h14⟩
    rw [opt_zero hz, List.append_nil]
    exact I
  · rw [opt_pos hs hz] at hall ⊢
    exact free_one Q.V Q.P Q.hp Q.hfree Q.hSf I hc hpc (b := (p, s * n)) hdi hall fun st3 I3 hpc3 hsv ↦ .done _ ⟨.inr hpc3, I3, (hsv .r14 rfl).trans h14⟩

/-- **The groups' buffer** (50 to 55). -/
theorem buf_step (hi : i < 6) {v : BitVec 64 × Nat} (h0 : UsizeAt m0.dmem (off (recP Pt i) 80) v.2) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st)
    (hpc : st.pc = Host.addrOf (k + 50)) (h14 : reg st.data .r14 = recP Pt i) (h15 : reg st.data .r15 = v.1) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)]) (hall : d ++ (opt (v.1, 32 * v.2) ++ r) = allB Pt) :
    Eventually (step1 Host.exe) (In Pt k rt S σ m0 mp 55 i (d ++ opt (v.1, 32 * v.2)) fun _ ↦ True) st := by
  have hr' : ∃ r', opt (v.1, 32 * v.2) ++ r = r' ++ [(Pt.tables, 6 * tableBytes)] := by obtain ⟨r', rfl⟩ := hr; exact ⟨_, (List.append_assoc ..).symm⟩
  have w0 := rec_word Q I.tail hi hall hr' (by decide) h0
  refine Eventually.bind (walk_tail (A := bufT) (vs := [recP Pt i, Pt.tables, BitVec.ofNat 64 i, v.1, BitVec.ofNat 64 v.2]) (x := [(recP Pt i, 224)]) I.tail Q.hp wBuf rfl Q.V Q.P (rec_area Q I.tail hi hall hr')
    (List.pairwise_singleton _ _) hpc rfl ⟨I.rbp, I.r13, h14.trans (add_ofInt_zero _).symm, h15, trivial⟩ ⟨w0, trivial⟩ trivial rfl rfl rfl ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ opt_free Q (c := 54) (t := 55) (s := 32) (p := v.1) (n := v.2) (by decide) (by decide) (I.leaf B1 hd1 (hl1.1.regs _ _ (show wBuf.S0.reg .rbp = some (.label "free") by decide +kernel))
        (hl1.1.regs _ _ (show wBuf.S0.reg .r13 = some (.var 21) by decide +kernel))) ((hl1.1.regs _ _ (show wBuf.S0.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _)) (.inl ⟨?_, hl1.2.2⟩) hall,
      fun st1 hl1 B1 hd1 ↦ opt_free Q (c := 54) (t := 55) (s := 32) (p := v.1) (n := v.2) (by decide) (by decide) (I.leaf B1 hd1 (hl1.1.regs _ _ (show wBuf.S1.reg .rbp = some (.label "free") by decide +kernel))
        (hl1.1.regs _ _ (show wBuf.S1.reg .r13 = some (.var 21) by decide +kernel))) ((hl1.1.regs _ _ (show wBuf.S1.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _))
        (.inr ⟨?_, hl1.2.2, hl1.1.regs _ _ (show wBuf.S1.reg .rdi = some (.var 22) by decide +kernel)⟩) hall, trivial⟩) fun st2 h2 ↦ .done _ ⟨h2.1.elim id id, h2.2.1, h2.2.2, trivial⟩
  all_goals
    have hc := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 v.2) (BitVec.ofNat 64 0) = _ at hc
    rw [test_zero h0.1] at hc
    simpa using hc

/-- **The columns read** (55 to 60). -/
theorem used_step (hi : i < 6) {v : BitVec 64 × Nat} (h0 : UsizeAt m0.dmem (off (recP Pt i) 104) v.2) (h1 : UsizeAt m0.dmem (off (recP Pt i) 112) v.1.toNat) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st)
    (hpc : st.pc = Host.addrOf (k + 55)) (h14 : reg st.data .r14 = recP Pt i) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)]) (hall : d ++ (opt (v.1, 8 * v.2) ++ r) = allB Pt) :
    Eventually (step1 Host.exe) (In Pt k rt S σ m0 mp 60 i (d ++ opt (v.1, 8 * v.2)) fun _ ↦ True) st := by
  have hr' : ∃ r', opt (v.1, 8 * v.2) ++ r = r' ++ [(Pt.tables, 6 * tableBytes)] := by obtain ⟨r', rfl⟩ := hr; exact ⟨_, (List.append_assoc ..).symm⟩
  have w0 := rec_word Q I.tail hi hall hr' (by decide) h0
  have w1 := rec_word Q I.tail hi hall hr' (by decide) h1
  refine Eventually.bind (walk_tail (A := usedT) (vs := [recP Pt i, Pt.tables, BitVec.ofNat 64 i, BitVec.ofNat 64 v.2, BitVec.ofNat 64 v.1.toNat]) (x := [(recP Pt i, 224)]) I.tail Q.hp wUsed rfl Q.V Q.P (rec_area Q I.tail hi hall hr')
    (List.pairwise_singleton _ _) hpc rfl ⟨I.rbp, I.r13, h14.trans (add_ofInt_zero _).symm, trivial⟩ ⟨w0, w1, trivial⟩ trivial rfl rfl rfl ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ opt_free Q (c := 59) (t := 60) (s := 8) (p := v.1) (n := v.2) (by decide) (by decide) (I.leaf B1 hd1 (hl1.1.regs _ _ (show wUsed.S0.reg .rbp = some (.label "free") by decide +kernel))
        (hl1.1.regs _ _ (show wUsed.S0.reg .r13 = some (.var 21) by decide +kernel))) ((hl1.1.regs _ _ (show wUsed.S0.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _)) (.inl ⟨?_, hl1.2.2⟩) hall,
      fun st1 hl1 B1 hd1 ↦ opt_free Q (c := 59) (t := 60) (s := 8) (p := v.1) (n := v.2) (by decide) (by decide) (I.leaf B1 hd1 (hl1.1.regs _ _ (show wUsed.S1.reg .rbp = some (.label "free") by decide +kernel))
        (hl1.1.regs _ _ (show wUsed.S1.reg .r13 = some (.var 21) by decide +kernel))) ((hl1.1.regs _ _ (show wUsed.S1.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _))
        (.inr ⟨?_, hl1.2.2, (hl1.1.regs _ _ (show wUsed.S1.reg .rdi = some (.var 23) by decide +kernel)).trans (ofNat_self v.1)⟩) hall, trivial⟩) fun st2 h2 ↦ .done _ ⟨h2.1.elim id id, h2.2.1, h2.2.2, trivial⟩
  all_goals
    have hc := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 v.2) (BitVec.ofNat 64 0) = _ at hc
    rw [test_zero h0.1] at hc
    simpa using hc

/-- The jump back to the loop's head (65 to 19). -/
theorem join_step (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st) (hpc : st.pc = Host.addrOf (k + 19) ∨ st.pc = Host.addrOf (k + 65)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 19) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i d st') st := by
  rcases hpc with hpc | hpc
  · exact .done _ ⟨hpc, I⟩
  exact walk_tail (A := nextT 65) (vs := [0, 0, BitVec.ofNat 64 i]) (x := []) I.tail Q.hp wJoin rfl Q.V Q.P (fun _ h ↦ absurd h List.not_mem_nil) .nil hpc rfl ⟨I.rbp, I.r13, trivial⟩ ⟨I.loc.six, trivial⟩ trivial rfl rfl rfl
    ⟨trivial, trivial⟩ (by decide +kernel) ⟨fun st1 hl1 B1 hd1 ↦ .done _ ⟨hl1.2.2, I.leaf B1 hd1 (hl1.1.regs _ _ (show wJoin.S0.reg .rbp = some (.label "free") by decide +kernel))
      (hl1.1.regs _ _ (show wJoin.S0.reg .r13 = some (.var 21) by decide +kernel))⟩, trivial⟩

/-- **The state** (60 to 19). -/
theorem state_step (hi : i < 6) {o : Option (BitVec 64 × Nat)} {w rws : Nat} {X : Option State} (h : StateAt m0.dmem (off (recP Pt i) 152) w rws o X) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st)
    (hpc : st.pc = Host.addrOf (k + 60)) (h14 : reg st.data .r14 = recP Pt i) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)])
    (hall : d ++ (((o.toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r ↦ 0 < r.2) ++ r) = allB Pt) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 19) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i (d ++ ((o.toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r ↦ 0 < r.2)) st') st := by
  have hr' : ∃ r', ((o.toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r ↦ 0 < r.2) ++ r = r' ++ [(Pt.tables, 6 * tableBytes)] := by obtain ⟨r', rfl⟩ := hr; exact ⟨_, (List.append_assoc ..).symm⟩
  -- The capacity word, the pointer word, and the test's value.
  obtain ⟨cap, p, hcap, hw1, hv⟩ : ∃ (cap : Nat) (p : BitVec 64), UsizeAt m0.dmem (off (recP Pt i) 152) cap ∧ ByteWord st.data.dmem (recP Pt i + BitVec.ofNat 64 160) 8 p ∧
      ((o = none ∧ cap = 2 ^ 64 - 1) ∨ o = some (p, cap)) := by
    match o, X, h with
    | none, none, h =>
      have ha := (rec_area Q I.tail hi hall hr' _ (List.mem_singleton_self _)).1.1
      obtain ⟨p, hp⟩ := byteWord_of_mapped (a := recP Pt i + BitVec.ofNat 64 160) fun j hj ↦ by
        have := ha (160 + j) (by show 160 + j < 224; omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      exact ⟨_, p, h, hp, .inl ⟨rfl, rfl⟩⟩
    | some v, some _, h =>
      obtain ⟨⟨⟨_, -, hp, -⟩, hc⟩, -⟩ := h
      rw [off_off] at hp
      have := rec_word Q I.tail hi hall hr' (by decide) hp
      rw [ofNat_self] at this
      exact ⟨v.2, v.1, hc, this, .inr rfl⟩
  have w0 := rec_word Q I.tail hi hall hr' (by decide) hcap
  have key : ∀ {st1 : MachineState}, Inv rt S σ (allB Pt) m0 mp Pt.tables i d st1 → reg st1.data .r14 = recP Pt i → (((o = none ∨ cap = 0) ∧ st1.pc = Host.addrOf (k + 19)) ∨ ((o ≠ none ∧ cap ≠ 0) ∧ st1.pc = Host.addrOf (k + 64) ∧ reg st1.data .rdi = p)) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 19) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i (d ++ ((o.toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r ↦ 0 < r.2)) st') st1 := fun {st1} I1 h1 hx ↦ by
    rcases hv with ⟨rfl, -⟩ | rfl
    · rcases hx with ⟨-, hx⟩ | ⟨hx, -⟩
      · exact .done _ ⟨hx, by rw [show (((none : Option (BitVec 64 × Nat)).toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r ↦ 0 < r.2) = [] from rfl, List.append_nil]; exact I1⟩
      · exact absurd rfl hx.1
    · exact Eventually.bind (opt_free Q (c := 64) (t := 19) (s := 192) (p := p) (n := cap) (by decide) (by decide) I1 h1 (hx.imp (fun h ↦ ⟨h.1.resolve_left (by simp), h.2⟩) fun h ↦ ⟨h.1.2, h.2⟩) hall) fun st2 h2 ↦ join_step Q h2.2.1 h2.1
  have tst : ∀ b, ((!((BitVec.ofNat 64 cap).msb == CmpOp.subV.apply .W64 (BitVec.ofNat 64 cap) (BitVec.ofNat 64 0))) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 cap) (BitVec.ofNat 64 0)) = b → b = decide (o = none ∨ cap = 0) := fun b hb ↦ by
    subst hb
    rcases hv with ⟨rfl, rfl⟩ | rfl
    · simp only [true_or, decide_true]
      decide +kernel
    · have hc : cap < 2 ^ 63 := by
        by_cases hz : cap = 0
        · omega
        have hb : (p, 192 * cap) ∈ allB Pt := by
          rw [← hall]
          exact List.mem_append_right _ (List.mem_append_left _ (by show (p, 192 * cap) ∈ opt (p, 192 * cap); rw [opt_pos (by decide) hz]; exact List.mem_singleton_self _))
        have := small Q hb
        simp only at this
        omega
      rw [test_neg hc]
      simp
  refine walk_tail (A := stateT) (vs := [recP Pt i, Pt.tables, BitVec.ofNat 64 i, BitVec.ofNat 64 cap, p]) (x := [(recP Pt i, 224)]) I.tail Q.hp wState rfl Q.V Q.P (rec_area Q I.tail hi hall hr')
    (List.pairwise_singleton _ _) hpc rfl ⟨I.rbp, I.r13, h14.trans (add_ofInt_zero _).symm, trivial⟩ ⟨w0, hw1, trivial⟩ trivial rfl rfl rfl ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ key (I.leaf B1 hd1 (hl1.1.regs _ _ (show wState.S0.reg .rbp = some (.label "free") by decide +kernel))
        (hl1.1.regs _ _ (show wState.S0.reg .r13 = some (.var 21) by decide +kernel))) ((hl1.1.regs _ _ (show wState.S0.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _)) (.inl ⟨?_, hl1.2.2⟩),
      fun st1 hl1 B1 hd1 ↦ key (I.leaf B1 hd1 (hl1.1.regs _ _ (show wState.S1.reg .rbp = some (.label "free") by decide +kernel))
        (hl1.1.regs _ _ (show wState.S1.reg .r13 = some (.var 21) by decide +kernel))) ((hl1.1.regs _ _ (show wState.S1.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _))
        (.inr ⟨?_, hl1.2.2, hl1.1.regs _ _ (show wState.S1.reg .rdi = some (.var 23) by decide +kernel)⟩), trivial⟩
  · exact of_decide_eq_true (tst true hl1.2.1.1).symm
  · exact not_or.mp (of_decide_eq_false (tst false hl1.2.1.1).symm)

/-! ### The groups -/

/-- **The loop over the groups' right sides**, `j` at directive `c`, those before `j'` freed. -/
structure RtAt (Pt : Ptrs) (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) (i : Nat) (d : List Blk) (b : TableBufs) (c j j' : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + c)
  inv : Inv rt S σ (allB Pt) m0 mp Pt.tables i (d ++ sides (b.rights.take j')) st
  r14 : reg st.data .r14 = recP Pt i
  r15 : reg st.data .r15 = b.groups.1
  r12 : reg st.data .r12 = BitVec.ofNat 64 (b.rights.length - j)
  rbx : reg st.data .rbx = off b.groups.1 (32 * j) + BitVec.ofInt 64 16

/-- On to the next group (39 to 43 or 50). -/
theorem move_step {b : TableBufs} {j : Nat} (hj : j < b.rights.length) (hlen : b.rights.length < 2 ^ 64) (h : RtAt Pt k rt S σ m0 mp i d b 39 j (j + 1) st) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < b.rights.length ∧ RtAt Pt k rt S σ m0 mp i d b 43 (j + 1) (j + 1) st') ∨
      (j + 1 = b.rights.length ∧ st'.pc = Host.addrOf (k + 50) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i (d ++ sides (b.rights.take (j + 1))) st' ∧ reg st'.data .r14 = recP Pt i ∧ reg st'.data .r15 = b.groups.1)) st := by
  have e1 : BinOp.sub.apply .W64 (BitVec.ofNat 64 (b.rights.length - j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (b.rights.length - (j + 1)) := by
    rw [sub64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have e2 : BinOp.add.apply .W64 (BitVec.ofNat 64 32) (off b.groups.1 (32 * j) + BitVec.ofInt 64 16) = off b.groups.1 (32 * (j + 1)) + BitVec.ofInt 64 16 := by
    rw [add64, off, off, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 32), ← BitVec.add_assoc b.groups.1]
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofInt 64 16), ← BitVec.add_assoc]
  have I := h.inv
  refine walk_tail (A := moveT 39) (vs := [0, recP Pt i, BitVec.ofNat 64 i, b.groups.1, BitVec.ofNat 64 (b.rights.length - j), off b.groups.1 (32 * j) + BitVec.ofInt 64 16]) (x := []) I.tail Q.hp wMove rfl Q.V Q.P (fun _ h ↦ absurd h List.not_mem_nil) .nil
    h.pc rfl ⟨I.rbp, I.r13, h.r14, h.r15, h.r12, h.rbx, trivial⟩ trivial trivial rfl rfl rfl ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ .done _ (.inr ⟨?_, hl1.2.2, I.leaf B1 hd1 (hl1.1.regs _ _ (show wMove.S0.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wMove.S0.reg .r13 = some (.var 21) by decide +kernel)),
        hl1.1.regs _ _ (show wMove.S0.reg .r14 = some (.var 20) by decide +kernel), hl1.1.regs _ _ (show wMove.S0.reg .r15 = some (.var 22) by decide +kernel)⟩),
      fun st1 hl1 B1 hd1 ↦ .done _ (.inl ⟨?_, hl1.2.2, I.leaf B1 hd1 (hl1.1.regs _ _ (show wMove.S0.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wMove.S0.reg .r13 = some (.var 21) by decide +kernel)),
        hl1.1.regs _ _ (show wMove.S0.reg .r14 = some (.var 20) by decide +kernel), hl1.1.regs _ _ (show wMove.S0.reg .r15 = some (.var 22) by decide +kernel),
        (hl1.1.regs _ _ (show wMove.S0.reg .r12 = some (.bin .sub .W64 (.var 23) (.lit 1)) by decide +kernel)).trans e1, (hl1.1.regs _ _ (show wMove.S0.reg .rbx = some (.bin .add .W64 (.lit 32) (.var 24)) by decide +kernel)).trans e2⟩), trivial⟩
  all_goals
    have hc := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (b.rights.length - j)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _ at hc
    rw [e1, test_zero (by omega)] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
    omega

/-- **The right side of group `j`** (43 to 39). -/
theorem right_step {b : TableBufs} {j : Nat} (hj : j < b.rights.length) (hcap : b.rights.length ≤ b.groups.2) (hg : (b.groups.1, 32 * b.groups.2) ∈ r)
    (h0 : UsizeAt m0.dmem (off b.groups.1 (32 * j + 8)) (b.rights.getD j default).2) (h1 : UsizeAt m0.dmem (off b.groups.1 (32 * j + 16)) (b.rights.getD j default).1.toNat)
    (hall : d ++ (sides b.rights ++ r) = allB Pt) (h : RtAt Pt k rt S σ m0 mp i d b 43 j j st) : Eventually (step1 Host.exe) (RtAt Pt k rt S σ m0 mp i d b 39 j (j + 1)) st := by
  have I := h.inv
  generalize hv : b.rights.getD j default = v at h0 h1
  have ev : b.rights[j] = v := by rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have etk : sides (b.rights.take (j + 1)) = sides (b.rights.take j) ++ opt (v.1, 32 * v.2) := by rw [List.take_succ_eq_append_getElem hj, sides_snoc, ev]
  have hall1 : (d ++ sides (b.rights.take j)) ++ (opt (v.1, 32 * v.2) ++ (sides (b.rights.drop (j + 1)) ++ r)) = allB Pt := by
    rw [← hall]
    conv_rhs => rw [← List.take_append_drop (j + 1) b.rights]
    rw [show sides (b.rights.take (j + 1) ++ b.rights.drop (j + 1)) = sides (b.rights.take (j + 1)) ++ sides (b.rights.drop (j + 1)) by simp only [sides, List.map_append, List.filter_append], etk]
    simp only [List.append_assoc]
  have hg1 : (b.groups.1, 32 * b.groups.2) ∈ opt (v.1, 32 * v.2) ++ (sides (b.rights.drop (j + 1)) ++ r) := List.mem_append_right _ (List.mem_append_right _ hg)
  have w0 := word_now Q I.tail hall1 hg1 (o := 32 * j + 8) (by simp only; omega) h0
  have w1 := word_now Q I.tail hall1 hg1 (o := 32 * j + 16) (by simp only; omega) h1
  rw [← off_off] at w0 w1
  have har : ∀ y ∈ [(off b.groups.1 (32 * j), 32)], (Mapped st.data.dmem y.1 y.2 ∧ NoWrap y.1 y.2) ∧ Apart (stackBelow m0 80) 88 y.1 y.2 := fun y hy ↦ by
    rw [List.mem_singleton.mp hy]
    exact area_now Q I.tail hall1 hg1 (o := 32 * j) (n := 32) (by simp only; omega) (by decide)
  refine walk_tail (A := rightT) (vs := [off b.groups.1 (32 * j), recP Pt i, BitVec.ofNat 64 i, b.groups.1, BitVec.ofNat 64 (b.rights.length - j), BitVec.ofNat 64 v.2, BitVec.ofNat 64 v.1.toNat]) (x := [(off b.groups.1 (32 * j), 32)]) I.tail Q.hp wRight rfl Q.V Q.P har
    (List.pairwise_singleton _ _) h.pc rfl ⟨I.rbp, I.r13, h.r14, h.r15, h.r12, h.rbx, trivial⟩ ⟨w0, w1, trivial⟩ trivial rfl rfl rfl ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ ?_, fun st1 hl1 B1 hd1 ↦ ?_, trivial⟩
  all_goals
    have hc := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BitVec.ofNat 64 v.2) (BitVec.ofNat 64 0) = _ at hc
    rw [test_zero h0.1] at hc
  · have hz : v.2 = 0 := by simpa using hc
    refine .done _ ⟨hl1.2.2, ?_, hl1.1.regs _ _ (show wRight.S0.reg .r14 = some (.var 20) by decide +kernel), hl1.1.regs _ _ (show wRight.S0.reg .r15 = some (.var 22) by decide +kernel),
      hl1.1.regs _ _ (show wRight.S0.reg .r12 = some (.var 23) by decide +kernel), hl1.1.regs _ _ (show wRight.S0.reg .rbx = some (.ptr 1 16) by decide +kernel)⟩
    rw [etk, opt_zero hz, List.append_nil]
    exact I.leaf B1 hd1 (hl1.1.regs _ _ (show wRight.S0.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wRight.S0.reg .r13 = some (.var 21) by decide +kernel))
  · have hz : v.2 ≠ 0 := by simpa using hc
    have I1 := I.leaf B1 hd1 (hl1.1.regs _ _ (show wRight.S1.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wRight.S1.reg .r13 = some (.var 21) by decide +kernel))
    rw [opt_pos (by decide) hz] at hall1 etk
    refine free_one Q.V Q.P Q.hp Q.hfree Q.hSf I1 (c := 47) (by decide) hl1.2.2 (b := (v.1, 32 * v.2)) ((hl1.1.regs _ _ (show wRight.S1.reg .rdi = some (.var 25) by decide +kernel)).trans (ofNat_self v.1)) hall1 fun st3 I3 hpc3 hsv ↦ ?_
    rw [List.append_assoc, ← etk] at I3
    refine walk_tail (A := moveT 48) (vs := [0, recP Pt i, BitVec.ofNat 64 i, b.groups.1, BitVec.ofNat 64 (b.rights.length - j), off b.groups.1 (32 * j) + BitVec.ofInt 64 16]) (x := []) I3.tail Q.hp wBack rfl Q.V Q.P (fun _ h ↦ absurd h List.not_mem_nil) .nil
      hpc3 rfl ⟨I3.rbp, I3.r13, (hsv .r14 rfl).trans (hl1.1.regs _ _ (show wRight.S1.reg .r14 = some (.var 20) by decide +kernel)), (hsv .r15 rfl).trans (hl1.1.regs _ _ (show wRight.S1.reg .r15 = some (.var 22) by decide +kernel)),
        (hsv .r12 rfl).trans (hl1.1.regs _ _ (show wRight.S1.reg .r12 = some (.var 23) by decide +kernel)), (hsv .rbx rfl).trans (hl1.1.regs _ _ (show wRight.S1.reg .rbx = some (.ptr 1 16) by decide +kernel)), trivial⟩ trivial trivial rfl rfl rfl
      ⟨trivial, trivial⟩ (by decide +kernel) ⟨fun st4 hl4 B4 hd4 ↦ .done _ ⟨hl4.2.2, I3.leaf B4 hd4 (hl4.1.regs _ _ (show wBack.S0.reg .rbp = some (.label "free") by decide +kernel)) (hl4.1.regs _ _ (show wBack.S0.reg .r13 = some (.var 21) by decide +kernel)),
        hl4.1.regs _ _ (show wBack.S0.reg .r14 = some (.var 20) by decide +kernel), hl4.1.regs _ _ (show wBack.S0.reg .r15 = some (.var 22) by decide +kernel), hl4.1.regs _ _ (show wBack.S0.reg .r12 = some (.var 23) by decide +kernel),
        hl4.1.regs _ _ (show wBack.S0.reg .rbx = some (.var 24) by decide +kernel)⟩, trivial⟩

/-- What the groups' loop leaves (50). -/
abbrev RtDone (Pt : Ptrs) (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) (i : Nat) (d : List Blk) (b : TableBufs) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 50) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i (d ++ sides b.rights) st ∧ reg st.data .r14 = recP Pt i ∧ reg st.data .r15 = b.groups.1

/-- **All right sides from `j`** (43 to 50). -/
theorem right_loop {b : TableBufs} (hlen : b.rights.length < 2 ^ 64) (hcap : b.rights.length ≤ b.groups.2) (hg : (b.groups.1, 32 * b.groups.2) ∈ r)
    (hw : ∀ j < b.rights.length, UsizeAt m0.dmem (off b.groups.1 (32 * j + 8)) (b.rights.getD j default).2 ∧ UsizeAt m0.dmem (off b.groups.1 (32 * j + 16)) (b.rights.getD j default).1.toNat)
    (hall : d ++ (sides b.rights ++ r) = allB Pt) : ∀ n j st, b.rights.length - j = n → j < b.rights.length → RtAt Pt k rt S σ m0 mp i d b 43 j j st → Eventually (step1 Host.exe) (RtDone Pt k rt S σ m0 mp i d b) st := by
  intro n
  induction n with
  | zero => intro j st hn hj; omega
  | succ n ih =>
    intro j st hn hj h
    refine Eventually.bind (right_step Q hj hcap hg (hw j hj).1 (hw j hj).2 hall h) fun st1 h1 ↦ Eventually.bind (move_step Q hj hlen h1) fun st2 h2 ↦ ?_
    rcases h2 with ⟨hj2, h2⟩ | ⟨hj2, hpc, hI, h14, h15⟩
    · exact ih (j + 1) st2 (by omega) hj2 h2
    · rw [hj2, List.take_length] at hI
      exact .done _ ⟨hpc, hI, h14, h15⟩

/-- **The groups' right sides** (31 to 50). -/
theorem groups_step (hi : i < 6) {b : TableBufs} (hptr : UsizeAt m0.dmem (off (recP Pt i) 88) b.groups.1.toNat) (hn : UsizeAt m0.dmem (off (recP Pt i) 96) b.rights.length) (hcap : b.rights.length ≤ b.groups.2)
    (hw : ∀ j < b.rights.length, UsizeAt m0.dmem (off b.groups.1 (32 * j + 8)) (b.rights.getD j default).2 ∧ UsizeAt m0.dmem (off b.groups.1 (32 * j + 16)) (b.rights.getD j default).1.toNat)
    (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st) (hpc : st.pc = Host.addrOf (k + 31)) (h14 : reg st.data .r14 = recP Pt i) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)])
    (hall : d ++ (sides b.rights ++ (opt (b.groups.1, 32 * b.groups.2) ++ r)) = allB Pt) : Eventually (step1 Host.exe) (RtDone Pt k rt S σ m0 mp i d b) st := by
  have hr' : ∃ r', sides b.rights ++ (opt (b.groups.1, 32 * b.groups.2) ++ r) = r' ++ [(Pt.tables, 6 * tableBytes)] := by
    obtain ⟨r', rfl⟩ := hr
    exact ⟨sides b.rights ++ (opt (b.groups.1, 32 * b.groups.2) ++ r'), by simp only [List.append_assoc]⟩
  have w0 := rec_word Q I.tail hi hall hr' (by decide) hptr
  have w1 := rec_word Q I.tail hi hall hr' (by decide) hn
  rw [ofNat_self] at w0
  refine walk_tail (A := groupsT) (vs := [recP Pt i, Pt.tables, BitVec.ofNat 64 i, b.groups.1, BitVec.ofNat 64 b.rights.length]) (x := [(recP Pt i, 224)]) I.tail Q.hp wGroups rfl Q.V Q.P (rec_area Q I.tail hi hall hr')
    (List.pairwise_singleton _ _) hpc rfl ⟨I.rbp, I.r13, h14.trans (add_ofInt_zero _).symm, trivial⟩ ⟨w0, w1, trivial⟩ trivial rfl rfl rfl ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ ?_, fun st1 hl1 B1 hd1 ↦ ?_, trivial⟩
  all_goals
    have hc := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 b.rights.length) (BitVec.ofNat 64 b.rights.length)) (BitVec.ofNat 64 0) = _ at hc
    rw [show ∀ x : BitVec 64, BinOp.and.apply .W64 x x = x from fun x ↦ BitVec.and_self, test_zero hn.1] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · refine .done _ ⟨hl1.2.2, ?_, (hl1.1.regs _ _ (show wGroups.S0.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _), hl1.1.regs _ _ (show wGroups.S0.reg .r15 = some (.var 22) by decide +kernel)⟩
    rw [List.length_eq_zero_iff.mp hc, show sides [] = [] from rfl, List.append_nil]
    exact I.leaf B1 hd1 (hl1.1.regs _ _ (show wGroups.S0.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wGroups.S0.reg .r13 = some (.var 21) by decide +kernel))
  · refine right_loop Q (r := opt (b.groups.1, 32 * b.groups.2) ++ r) hn.1 hcap (List.mem_append_left _ (by rw [opt_pos (by decide) (by omega)]; exact List.mem_singleton_self _)) hw hall _ 0 st1 rfl (by omega)
      ⟨hl1.2.2, ?_, (hl1.1.regs _ _ (show wGroups.S1.reg .r14 = some (.ptr 1 0) by decide +kernel)).trans (add_ofInt_zero _), hl1.1.regs _ _ (show wGroups.S1.reg .r15 = some (.var 22) by decide +kernel),
        hl1.1.regs _ _ (show wGroups.S1.reg .r12 = some (.var 23) by decide +kernel), (hl1.1.regs _ _ (show wGroups.S1.reg .rbx = some (.bin .add .W64 (.var 22) (.lit 16)) by decide +kernel)).trans ?_⟩
    · rw [List.take_zero, show sides [] = [] from rfl, List.append_nil]
      exact I.leaf B1 hd1 (hl1.1.regs _ _ (show wGroups.S1.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wGroups.S1.reg .r13 = some (.var 21) by decide +kernel))
    · show BinOp.add.apply .W64 b.groups.1 (BitVec.ofNat 64 16) = b.groups.1 + BitVec.ofNat 64 (32 * 0) + BitVec.ofNat 64 16
      rw [add64, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-! ### The tables -/

omit Q in
theorem ex_app (x : List Blk) {r : List Blk} {b : Blk} (h : ∃ r', r = r' ++ [b]) : ∃ r', x ++ r = r' ++ [b] := by
  obtain ⟨r', rfl⟩ := h
  exact ⟨x ++ r', (List.append_assoc ..).symm⟩

/-- **Table `i`** (23 to 19). -/
theorem table_step (hi : i < 6) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st) (hpc : st.pc = Host.addrOf (k + 23)) (hr : ∃ r', r = r' ++ [(Pt.tables, 6 * tableBytes)])
    (hall : d ++ ((Pt.bufs.getD i default).blocks ++ r) = allB Pt) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 19) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables i (d ++ (Pt.bufs.getD i default).blocks) st') st := by
  have hT := Q.tabs.2 i (by rw [Q.len]; exact hi)
  generalize Pt.bufs.getD i default = b at hT hall ⊢
  have hF := hT.form
  rw [blocks_parts] at hall ⊢
  generalize hst : ((b.state.toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r ↦ 0 < r.2) = sb at hall ⊢
  simp only [List.append_assoc] at hall ⊢
  obtain ⟨⟨⟨_, -, l1, -⟩, l0⟩, -⟩ := hF.lin
  obtain ⟨⟨⟨gc, g0', g1, g2, g3, -⟩, g0⟩, gl⟩ := hF.groups
  obtain ⟨⟨⟨_, -, u1, -⟩, u0⟩, -⟩ := hF.used
  have hS := hT.state
  rw [off_off] at l1 g0 g0' u0
  rw [off_off, off_off] at g1 g2 u1
  have egc : gc = b.groups.2 := usizeAt_inj g0' g0
  subst egc
  rw [← gl] at g2 g3
  refine Eventually.bind (lin_step Q hi l0 l1 I hpc (ex_app _ (ex_app _ (ex_app _ (ex_app _ hr)))) hall) fun st1 h1 ↦ ?_
  refine Eventually.bind (groups_step Q hi (b := b) g1 g2 g3 (fun j hj ↦ ?_) h1.2.1 h1.1 h1.2.2.1 (ex_app _ (ex_app _ hr)) (by rw [List.append_assoc]; exact hall)) fun st2 h2 ↦ ?_
  · obtain ⟨-, ⟨⟨_, -, a1, -⟩, a0⟩, -⟩ := hF.rights j (gl ▸ hj)
    rw [off_off] at a1
    exact ⟨a0, a1⟩
  refine Eventually.bind (buf_step Q hi (v := b.groups) g0 h2.2.1 h2.1 h2.2.2.1 h2.2.2.2 (ex_app _ (ex_app _ hr)) (by simp only [List.append_assoc]; exact hall)) fun st3 h3 ↦ ?_
  refine Eventually.bind (used_step Q hi (v := b.used) u0 u1 h3.2.1 h3.1 h3.2.2.1 (ex_app _ hr) (by simp only [List.append_assoc]; exact hall)) fun st4 h4 ↦ ?_
  refine Eventually.bind (state_step Q hi hS h4.2.1 h4.1 h4.2.2.1 hr (by rw [hst]; simp only [List.append_assoc]; exact hall)) fun st5 h5 ↦ .done _ ⟨h5.1, ?_⟩
  have := h5.2
  rw [hst] at this
  simpa only [List.append_assoc] using this

/-- **On to the next table** (19 to 23 or 66). -/
theorem next_step (hi : i < 6) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables i d st) (hpc : st.pc = Host.addrOf (k + 19)) :
    Eventually (step1 Host.exe) (fun st' ↦ ((i + 1 < 6 ∧ st'.pc = Host.addrOf (k + 23)) ∨ (i + 1 = 6 ∧ st'.pc = Host.addrOf (k + 66))) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables (i + 1) d st') st := by
  have e1 : BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by rw [add64, ← BitVec.ofNat_add]
  have hlf : ∀ {st1 : MachineState}, Tail dF rt S σ (allB Pt) m0 mp d st1 → st1.data.dmem = st.data.dmem → reg st1.data .rbp = freeA → reg st1.data .r13 = BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) →
      Inv rt S σ (allB Pt) m0 mp Pt.tables (i + 1) d st1 := fun B hd h1 h2 ↦ ⟨B, h1, h2.trans e1, ⟨hd ▸ I.loc.tables, hd ▸ I.loc.vec, hd ▸ I.loc.six⟩⟩
  refine walk_tail (A := nextT 19) (vs := [0, 0, BitVec.ofNat 64 i]) (x := []) I.tail Q.hp wNext rfl Q.V Q.P (fun _ h ↦ absurd h List.not_mem_nil) .nil hpc rfl ⟨I.rbp, I.r13, trivial⟩ ⟨I.loc.six, trivial⟩ trivial rfl rfl rfl
    ⟨trivial, trivial, trivial⟩ (by decide +kernel)
    ⟨fun st1 hl1 B1 hd1 ↦ .done _ ⟨.inr ⟨?_, hl1.2.2⟩, hlf B1 hd1 (hl1.1.regs _ _ (show wNext.S0.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wNext.S0.reg .r13 = some (.bin .add .W64 (.var 21) (.lit 1)) by decide +kernel))⟩,
      fun st1 hl1 B1 hd1 ↦ .done _ ⟨.inl ⟨?_, hl1.2.2⟩, hlf B1 hd1 (hl1.1.regs _ _ (show wNext.S0.reg .rbp = some (.label "free") by decide +kernel)) (hl1.1.regs _ _ (show wNext.S0.reg .r13 = some (.bin .add .W64 (.var 21) (.lit 1)) by decide +kernel))⟩,
      trivial⟩
  all_goals
    have hc := hl1.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6) = _ at hc
    rw [e1, eq64] at hc
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · exact (by decide : ∀ i < 6, BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 6 → i + 1 = 6) i hi hc
  · by_contra hx
    exact hc (by rw [show i + 1 = 6 by omega])

/-- **All tables from `i`** (23 to 66). -/
theorem tables_loop : ∀ n i st, 6 - i = n → i < 6 → Inv rt S σ (allB Pt) m0 mp Pt.tables i ((Pt.bufs.take i).flatMap TableBufs.blocks) st → st.pc = Host.addrOf (k + 23) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 66) ∧ Inv rt S σ (allB Pt) m0 mp Pt.tables 6 (Pt.bufs.flatMap TableBufs.blocks) st') st := by
  intro n
  induction n with
  | zero => intro i st hn hi; omega
  | succ n ih =>
    intro i st hn hi I hpc
    have hl : i < Pt.bufs.length := by rw [Q.tabs.1, Q.len]; exact hi
    have e : Pt.bufs.getD i default = Pt.bufs[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
    have et : (Pt.bufs.take (i + 1)).flatMap TableBufs.blocks = (Pt.bufs.take i).flatMap TableBufs.blocks ++ (Pt.bufs.getD i default).blocks := by
      rw [List.take_succ_eq_append_getElem hl, List.flatMap_append, e, List.flatMap_singleton]
    refine Eventually.bind (table_step Q hi I hpc (r := (Pt.bufs.drop (i + 1)).flatMap TableBufs.blocks ++ [(Pt.tables, 6 * tableBytes)]) ⟨_, rfl⟩ ?_) fun st1 h1 ↦ Eventually.bind (next_step Q hi h1.2 h1.1) fun st2 h2 ↦ ?_
    · rw [allB, ← List.append_assoc, ← List.append_assoc, ← et, ← List.flatMap_append, List.take_append_drop]
    · rw [← et] at h2
      rcases h2 with ⟨⟨hi2, h2⟩ | ⟨hi2, h2⟩, I2⟩
      · exact ih (i + 1) st2 (by omega) hi2 I2 h2
      · refine .done _ ⟨h2, ?_⟩
        rw [hi2, show (6 : Nat) = Pt.bufs.length by rw [Q.tabs.1, Q.len], List.take_length] at I2
        rw [show (6 : Nat) = Pt.bufs.length by rw [Q.tabs.1, Q.len]]
        exact I2

end

end

end ProverAsm.Bus.X64.Table.Prove.DropVec
