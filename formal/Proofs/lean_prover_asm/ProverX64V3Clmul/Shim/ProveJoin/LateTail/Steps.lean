module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Kit
public import ProverX64V3Clmul.Shim.ProveJoin.LateTail.Walks
public import ProverX64V3Clmul.DropGlue.Contract
import ProverX64V3Clmul.DropGlue.Obj
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Heavy

/-!
# The drops before the return of `prove_execution`: one `Vec`, and a loop over an array

`At`: the run is at a directive, and the blocks still to free are at the addresses `A`, in their order. The addresses are read from the memory `d0` at the start of the drops: a drop changes no block that is still to free (`Here.same`), and not the frame.

- `one_step`: the drop of one `Vec`; `tst_step`: the start of a loop; `loop`: the loop.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateTail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverX64V3Clmul.Shim.ProveJoin.LateClaims (Here pred isE_iff isZ_iff ad_eval ptr_eval pred_eval block_got got_only got_word free_sym)
open ProverAsm.Bus.X64.BodyKit (KeptAt Home Seen own_live inRange_lt')
open ProverX64V3Clmul.DropGlue (vecFree optVecFree ptrOf)
open ProverAsm.Model.End (fieldOf)

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- **The run is at directive `i`, the blocks `l` at the addresses `A` are still to free**, in this order, and `rs` after them. `bl` has all the blocks that the drops free; the memory was `d0` at their start. -/
structure At [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat)
    (k : Nat) (s0 : MachineState) (d0 : DataMem) (bl rs : List (BitVec 64 × Nat)) (i : Nat) (A : List (BitVec 64)) (l : List (BitVec 64 × Nat)) (σ' : RtState) (st : MachineState) : Prop where
  here : Here rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 [] d0 i (l ++ rs) (l ++ rs) σ' st
  addr : l.map (·.1) = A
  sub : ∀ c ∈ l, c ∈ bl

/-- The buffer `p` of a `Vec` with the capacity `cap`. -/
def bufOf (cap p : BitVec 64) : List (BitVec 64) := if cap = 0 then [] else [p]

/-- A word of memory as a value. -/
def val (d : DataMem) (a : BitVec 64) : BitVec 64 := ptrOf d a 0

/-- The addresses that a turn of the loop frees, for the element at `e`. -/
def Lp.free (l : Lp) (d : DataMem) (e : BitVec 64) : List (BitVec 64) := (if l.head = l.mid then [] else vecFree d e) ++ (if l.opt then optVecFree d (e + BitVec.ofNat 64 l.o) else vecFree d (e + BitVec.ofNat 64 l.o))

end

public section

section values

theorem field_lt (d : DataMem) (a : BitVec 64) (k : Nat) : fieldOf d a k < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)

theorem val_nat (d : DataMem) (a : BitVec 64) : (val d a).toNat = fieldOf d a 0 := by
  unfold val ptrOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (field_lt d a 0)]

theorem val_word (d : DataMem) (a : BitVec 64) : (val d a).toNat = wordOf d a 8 := by
  rw [val_nat]
  unfold fieldOf
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

theorem ptrOf_one (d : DataMem) (a : BitVec 64) : ptrOf d a 1 = val d (a + BitVec.ofNat 64 8) := by
  unfold val ptrOf fieldOf
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

theorem vecFree_eq (d : DataMem) (a : BitVec 64) : vecFree d a = bufOf (val d a) (val d (a + BitVec.ofNat 64 8)) := by
  have h : fieldOf d a 0 = 0 ↔ val d a = 0 := by
    rw [← val_nat]
    exact ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
  unfold vecFree bufOf
  simp only [h, ptrOf_one]

theorem optFree_eq (d : DataMem) (a : BitVec 64) : optVecFree d a = if val d a = 0 ∨ 2 ^ 63 ≤ (val d a).toNat then [] else [val d (a + BitVec.ofNat 64 8)] := by
  have h : fieldOf d a 0 = 0 ↔ val d a = 0 := by
    rw [← val_nat]
    exact ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
  unfold optVecFree
  simp only [h, ptrOf_one, val_nat]

theorem noneC_iff [Kraken.Labels] {E : Env} {v : Sym} {t : Bool} (h : (noneC v).eval E = t) : t = true ↔ v.eval E = 0 ∨ 2 ^ 63 ≤ (v.eval E).toNat := by
  rw [← h]
  have h1 : (noneC v).eval E = ((v.eval E).msb || v.eval E == 0#64) := by
    simp [SBool.eval, Sym.eval, CmpOp.apply, low_W64, show (0#64).signed = 0 from rfl]
  rw [h1, BitVec.msb_eq_decide]
  simp [or_comm]

theorem cur_eval [Kraken.Labels] {E : Env} {e : BitVec 64} {c : Nat} (hE : E.base 1 = e) : e + BitVec.ofNat 64 c = (Sym.ptr 1 (c : Int)).eval E := by rw [ptr_eval, hE]

end values

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {k i : Nat} {s0 st : MachineState} {R : MachineState → Prop} {d0 : DataMem} {bl rs l : List (BitVec 64 × Nat)} {A : List (BitVec 64)}

local notation "At'" => At rt S σ T pool wp tb cell sc blocks W m0 lines' k s0 d0 bl rs

theorem allOf_vr {P : Reg64 × Sym → Prop} {l : List (Reg64 × Nat)} : AllOf P (vr l) ↔ ∀ r ∈ l, P (r.1, .var r.2) := by
  constructor
  · exact fun h r hr ↦ mem_of_allOf h (List.mem_map.mpr ⟨r, hr, rfl⟩)
  · refine fun h ↦ allOf_of_forall fun x hx ↦ ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact h r hr

theorem allOf_app {α : Type} {P : α → Prop} {l l' : List α} (h : AllOf P (l ++ l')) : AllOf P l ∧ AllOf P l' :=
  ⟨allOf_of_forall fun _ hx ↦ mem_of_allOf h (List.mem_append_left _ hx), allOf_of_forall fun _ hx ↦ mem_of_allOf h (List.mem_append_right _ hx)⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks [] W m0)
include H

/-- A word of the frame is as at the start. -/
theorem At.fword (h : At' i A l σ' st) {o : Nat} (ho : o + 8 ≤ 2888) : WordAt st.data.dmem (fr m0 o) 8 (val d0 (fr m0 o)).toNat := by
  have hm : Mapped st.data.dmem (fr m0 o) 8 := fun j hj ↦ h.here.kept.stk_map H (by rw [← fr_add]; exact H.xslot_stk (by omega))
  have e : wordOf d0 (fr m0 o) 8 = wordOf st.data.dmem (fr m0 o) 8 := wordOf_congr fun j hj ↦ by
    rw [← fr_add]
    exact (h.here.frame (o + j) (by omega) fun _ hr ↦ absurd hr List.not_mem_nil).symm
  rw [val_word, e]
  exact ProverAsm.Runtime.Hrk.wordAt_self hm

/-- A word of a block that is still held is as at the start. -/
theorem At.bword (h : At' i A l σ' st) {b : BitVec 64 × Nat} (hb : b ∈ l ++ rs) {o : Nat} (ho : o + 8 ≤ b.2) : WordAt st.data.dmem (b.1 + BitVec.ofNat 64 o) 8 (val d0 (b.1 + BitVec.ofNat 64 o)).toNat := by
  obtain ⟨hm, -⟩ := own_live h.here.kept hb
  have e1 : ∀ j, b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 j = b.1 + BitVec.ofNat 64 (o + j) := fun j ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm' : Mapped st.data.dmem (b.1 + BitVec.ofNat 64 o) 8 := fun j hj ↦ by rw [e1]; exact hm _ (by omega)
  have e : wordOf d0 (b.1 + BitVec.ofNat 64 o) 8 = wordOf st.data.dmem (b.1 + BitVec.ofNat 64 o) 8 := wordOf_congr fun j hj ↦ by
    rw [e1]
    exact (h.here.same b hb _ (inRange_lt' (by omega))).symm
  rw [val_word, e]
  exact ProverAsm.Runtime.Hrk.wordAt_self hm'

variable (hpl : Placed peCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2888 + 112 ≤ S)
include hpl hfree hSr

omit H hpl hfree hSr in
/-- The first block that is still to free. -/
theorem At.head {p : BitVec 64} (h : At' i (p :: A) l σ' st) : ∃ z l', l = (p, z) :: l' ∧ l'.map (·.1) = A ∧ ∀ c ∈ l', c ∈ bl := by
  cases l with
  | nil => exact absurd h.addr (by simp)
  | cons b l' =>
    obtain ⟨h1, h2⟩ := List.cons.inj h.addr
    exact ⟨b.2, l', by rw [← h1], h2, fun c hc ↦ h.sub c (List.mem_cons_of_mem _ hc)⟩

/-- **The drop of one `Vec`.** Its capacity is `cap` and its buffer `ptr`, in the registers and words that the template names. -/
theorem one_step (o : One) (hw : o.Ok) (hsv : (o.out.all fun r ↦ calleeSaved r.1) = true) {v18 v19 cap ptr : BitVec 64} (h : At' o.i (bufOf cap ptr ++ A) l σ' st)
    (hrg : ∀ r ∈ o.rg, reg st.data r.1 = ghosts m0 [v18, v19, cap, ptr, gotAddr "free"] r.2) (hfs : ∀ w ∈ o.fs, w.1 + 8 ≤ 2888 ∧ ghosts m0 [v18, v19, cap, ptr, gotAddr "free"] w.2 = val d0 (fr m0 w.1))
    (cont : ∀ st' σ'' l', At' o.n A l' σ'' st' → (∀ r ∈ o.out, reg st'.data r.1 = ghosts m0 [v18, v19, cap, ptr, gotAddr "free"] r.2) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hs, ha⟩ := got_only H h.here.kept free_sym
  have hc : ∀ {E : Env} {t : Bool}, E.vars = ghosts m0 [v18, v19, cap, ptr, gotAddr "free"] → o.cond.eval E = t → (t = true ↔ cap = 0) := fun {E t} hE ht ↦ by
    have e : (Sym.var 20).eval E = cap := by show E.vars 20 = cap; rw [hE]; rfl
    rw [← e]
    unfold One.cond at ht
    split at ht
    · exact isZ_iff ht
    · exact isE_iff ht
  refine go H hpl h.here.kept hw [v18, v19, cap, ptr, gotAddr "free"] 0 rfl rfl h.here.pc hs ha (.inl rfl) h.here.reach (allOf_vr.mpr hrg) ?_ ?_ ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl ⟨fun st' G K ↦ ?_, fun st' G K ↦ ?_, trivial⟩
  · refine allOf_of_forall fun w hw ↦ ?_
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      obtain ⟨h1, h2⟩ := hfs x hx
      show WordAt _ (fr m0 (x.1 + 8 - 8)) 8 (ghosts m0 _ x.2).toNat
      rw [Nat.add_sub_cancel, h2]
      exact h.fword H h1
    · rw [List.mem_singleton.mp hw]
      exact got_word h.here.kept free_sym
  · rw [List.all_append, Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr fun w hw ↦ ?_, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    simp
  · have h0 : cap = 0 := (hc rfl G.conds.1).mp rfl
    refine cont st' σ' l ⟨h.here.leaf H (fun _ hb ↦ hb) G K rfl rfl, ?_, h.sub⟩ (allOf_vr.mp G.regs)
    have := h.addr
    rwa [bufOf, ite_eq_left h0] at this
  · have h0 : cap ≠ 0 := fun hx ↦ Bool.false_ne_true ((hc rfl G.conds.1).mpr hx)
    have h' := h
    rw [bufOf, ite_eq_right h0] at h'
    obtain ⟨z, l', rfl, e1, e2⟩ := h'.head
    obtain ⟨g1, g2⟩ := allOf_app G.regs
    refine Here.free H hfree hSr h.here (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl g2.1 fun st'' σ'' h'' hr _ ↦ ?_
    exact cont st'' σ'' l' ⟨h'', e1, e2⟩ fun r hr' ↦ (hr _ (List.all_eq_true.mp hsv r hr')).trans (allOf_vr.mp g1 r hr')

/-- **The start of a loop** over the `n` elements at `p`. -/
theorem tst_step (t : Tst) (hw : t.Ok) (ho : t.o + 16 ≤ 2888) {bp p cnt : BitVec 64} (h : At' t.i A l σ' st) (hbp : reg st.data .rbp = bp) (hp : val d0 (fr m0 t.o) = p) (hn : val d0 (fr m0 (t.o + 8)) = cnt)
    (none : cnt = 0 → ∀ st', At' t.exit A l σ' st' → reg st'.data .rbp = bp → reg st'.data .rbx = p → Eventually (step1 Host.exe) R st')
    (some : cnt ≠ 0 → ∀ st', At' t.head A l σ' st' → reg st'.data .rbp = bp → reg st'.data .rbx = p → reg st'.data .r15 = p + BitVec.ofNat 64 t.c → reg st'.data .r14 = cnt → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine go H hpl h.here.kept hw [bp, p, cnt] 0 rfl rfl h.here.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h.here.reach ⟨hbp, trivial⟩ ⟨?_, ?_, trivial⟩ ?_ trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl
    ⟨fun st' G K ↦ ?_, fun st' G K ↦ ?_, trivial⟩
  · show WordAt _ (fr m0 (t.o + 8 - 8)) 8 p.toNat
    rw [Nat.add_sub_cancel, ← hp]
    exact h.fword H (by omega)
  · show WordAt _ (fr m0 (t.o + 8 + 8 - 8)) 8 cnt.toNat
    rw [Nat.add_sub_cancel, ← hn]
    exact h.fword H (by omega)
  · simp
  · exact none ((isZ_iff G.conds.1).mp rfl) st' ⟨h.here.leaf H (fun _ hb ↦ hb) G K rfl rfl, h.addr, h.sub⟩ G.regs.1 G.regs.2.1
  · exact some (fun hx ↦ absurd ((isZ_iff G.conds.1).mpr hx) (by decide)) st' ⟨h.here.leaf H (fun _ hb ↦ hb) G K rfl rfl, h.addr, h.sub⟩ G.regs.1 G.regs.2.1 (G.regs.2.2.2.1.trans (ad_eval _ _ _)) G.regs.2.2.1

/-! ## The loop -/

omit hpl hfree hSr in
/-- The array is still held. -/
theorem At.array {B : List (BitVec 64)} {p : BitVec 64} {z0 : Nat} (h : At' i (B ++ A) l σ' st) (hp : p ∈ A) (hz : ∀ c ∈ bl, c.1 = p → z0 ≤ c.2) : ∃ z, (p, z) ∈ l ∧ z0 ≤ z ∧ z < 2 ^ 56 := by
  have : p ∈ l.map (·.1) := by rw [h.addr]; exact List.mem_append_right _ hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp this
  exact ⟨c.2, hc, hz c (h.sub c hc) rfl, (own_live h.here.kept (List.mem_append_left _ hc)).2.2.2.1⟩

/-- The registers of a loop at the element `j`, with `n` elements left. -/
@[expose] def Lp.Regs (L : Lp) (bp p : BitVec 64) (j n : Nat) (m : MachineData) : Prop :=
  reg m .rbp = bp ∧ reg m .rbx = p ∧ reg m .r15 = p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.c ∧ reg m .r14 = BitVec.ofNat 64 n

variable {L : Lp} {bp p : BitVec 64} {j n : Nat}

/-- **The code from `mid`**: the last `Vec` of an element, and the step to the next one. -/
theorem mid_step (hw : L.Ok) (hsz : L.o + 16 ≤ L.sz) (hp : p ∈ A) (hz : ∀ c ∈ bl, c.1 = p → L.sz * (j + n + 1) ≤ c.2)
    (h : At' L.mid ((if L.opt then optVecFree d0 (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.o) else vecFree d0 (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.o)) ++ A) l σ' st) (hr : L.Regs bp p j (n + 1) st.data)
    (last : n = 0 → ∀ st' σ'' l', At' L.exit A l' σ'' st' → reg st'.data .rbp = bp → reg st'.data .rbx = p → Eventually (step1 Host.exe) R st')
    (more : n ≠ 0 → ∀ st' σ'' l', At' L.head A l' σ'' st' → L.Regs bp p (j + 1) n st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨z, hb, hle, hz56⟩ := h.array H hp hz
  have hb' : (p, z) ∈ l ++ rs := List.mem_append_left _ hb
  have e1 : L.sz * (j + n + 1) = L.sz * j + (L.sz * n + L.sz) := by rw [Nat.add_assoc, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  have hnb : n ≤ L.sz * n := Nat.le_mul_of_pos_left _ (by omega)
  have hnlt : n < 2 ^ 64 := by omega
  obtain ⟨hs, ha⟩ := block_got H h.here.kept hb' free_sym (o := L.sz * j) (n := L.sz) (by simp only; omega) (by omega)
  have sum : ∀ a, p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 a = p + BitVec.ofNat 64 (L.sz * j + a) := fun a ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w1 := h.bword H hb' (o := L.sz * j + L.o) (by simp only; omega)
  have w2 := h.bword H hb' (o := L.sz * j + (L.o + 8)) (by simp only; omega)
  simp only [← sum] at w1 w2
  obtain ⟨cap, hcap⟩ : ∃ c, c = val d0 (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.o) := ⟨_, rfl⟩
  obtain ⟨ptr, hptr⟩ : ∃ c, c = val d0 (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 (L.o + 8)) := ⟨_, rfl⟩
  have hfr : (if L.opt then optVecFree d0 (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.o) else vecFree d0 (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.o)) =
      if cap = 0 ∨ L.opt ∧ 2 ^ 63 ≤ cap.toNat then [] else [ptr] := by
    have e2 : p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.o + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 (L.o + 8) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [optFree_eq, vecFree_eq, e2, ← hcap, ← hptr]
    cases L.opt <;> simp [bufOf]
  rw [← hcap] at w1
  rw [← hptr] at w2
  rw [hfr] at h
  let vs := [bp, p, cap, ptr, BitVec.ofNat 64 (n + 1), p + BitVec.ofNat 64 (L.sz * j), gotAddr "free"]
  have hc : ∀ {E : Env} {t : Bool}, E.vars = ghosts m0 vs → L.cond.eval E = t → (t = true ↔ cap = 0 ∨ L.opt ∧ 2 ^ 63 ≤ cap.toNat) := fun {E t} hE ht ↦ by
    have e : (Sym.var 20).eval E = cap := by show E.vars 20 = cap; rw [hE]; rfl
    rw [← e]
    unfold Lp.cond at ht
    split at ht
    · rename_i ho
      simpa [ho] using noneC_iff ht
    · rename_i ho
      have h : t = true ↔ (Sym.var 20).eval E = 0 := isE_iff ht
      simpa [ho] using h
  have hl : ∀ {E : Env} {t : Bool}, E.vars = ghosts m0 vs → lastC.eval E = t → (t = true ↔ n = 0) := fun {E t} hE ht ↦ by
    have e : (Sym.var 22).eval E = BitVec.ofNat 64 (n + 1) := by show E.vars 22 = _; rw [hE]; rfl
    refine (isE_iff ht).trans ?_
    rw [pred_eval e]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt] at this
    exact this
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have next : ∀ a : BitVec 64, a = p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 (L.c + L.sz) → a = p + BitVec.ofNat 64 (L.sz * (j + 1)) + BitVec.ofNat 64 L.c := fun a ha ↦ by
    rw [ha, sum, BitVec.add_assoc, ← BitVec.ofNat_add, show L.sz * j + (L.c + L.sz) = L.sz * (j + 1) + L.c by rw [Nat.mul_add]; omega]
  refine go H hpl h.here.kept hw.2.1 vs 0 rfl rfl h.here.pc hs ha (.inl rfl) h.here.reach ⟨r1, r2, r3.trans (cur_eval rfl), r4, trivial⟩ ⟨w1, w2, got_word h.here.kept free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, trivial, rfl, trivial⟩ rfl
    ⟨fun st' G K ↦ ?_, fun st' G K ↦ ?_, fun st' G K ↦ ?_, trivial⟩
  · have h0 := (hc rfl G.conds.1).mp rfl
    refine last ((hl rfl G.conds.2.1).mp rfl) st' σ' l ⟨h.here.leaf H (fun _ hb ↦ hb) G K rfl rfl, ?_, h.sub⟩ G.regs.1 G.regs.2.1
    have := h.addr
    rwa [ite_eq_left h0] at this
  · have h0 := (hc rfl G.conds.1).mp rfl
    refine more (fun hx ↦ Bool.false_ne_true ((hl rfl G.conds.2.1).mpr hx)) st' σ' l ⟨h.here.leaf H (fun _ hb ↦ hb) G K rfl rfl, ?_, h.sub⟩ ⟨G.regs.1, G.regs.2.1, next _ (G.regs.2.2.1.trans (ptr_eval _ _ _)), G.regs.2.2.2.1.trans (pred_eval rfl)⟩
    have := h.addr
    rwa [ite_eq_left h0] at this
  · have h0 := fun hx ↦ Bool.false_ne_true ((hc rfl G.conds.1).mpr hx)
    have h' := h
    rw [ite_eq_right h0] at h'
    obtain ⟨z, l', rfl, e1, e2⟩ := h'.head
    refine Here.free H hfree hSr h.here (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl G.regs.2.2.2.2.1 fun st2 σ2 h2 hr2 _ ↦ ?_
    have h3 : At' L.ret A l' σ2 st2 := ⟨h2, e1, e2⟩
    refine go H hpl h2.kept hw.2.2 [bp, p, 0, 0, BitVec.ofNat 64 (n + 1), p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.c] 0 rfl rfl h2.pc (fun _ hr ↦ absurd hr List.not_mem_nil) .nil (.inl rfl) h2.reach
      ⟨(hr2 .rbp rfl).trans G.regs.1, (hr2 .rbx rfl).trans G.regs.2.1, (hr2 .r15 rfl).trans (G.regs.2.2.1.trans (ptr_eval _ _ _)), (hr2 .r14 rfl).trans G.regs.2.2.2.1, trivial⟩ trivial rfl trivial trivial trivial ⟨trivial, trivial, trivial⟩ rfl
      ⟨fun st' G K ↦ ?_, fun st' G K ↦ ?_, trivial⟩
    · refine last ?_ st' σ2 l' ⟨h2.leaf H (fun _ hb ↦ hb) G K rfl rfl, e1, e2⟩ G.regs.1 G.regs.2.1
      have := (isE_iff G.conds.1).mp rfl
      rw [pred_eval rfl] at this
      have := congrArg BitVec.toNat this
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt] at this
    · refine more (fun hx ↦ Bool.false_ne_true ((isE_iff G.conds.1).mpr (by rw [pred_eval rfl, hx]; rfl))) st' σ2 l' ⟨h2.leaf H (fun _ hb ↦ hb) G K rfl rfl, e1, e2⟩
        ⟨G.regs.1, G.regs.2.1, next _ ((G.regs.2.2.1.trans (ad_eval _ _ _)).trans ?_), G.regs.2.2.2.1.trans (pred_eval rfl)⟩
      show BitVec.ofNat 64 L.sz + (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 L.c) = _
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **One turn**, from the head. -/
theorem turn (hw : L.Ok) (hsz : L.o + 16 ≤ L.sz) (hp : p ∈ A) (hz : ∀ c ∈ bl, c.1 = p → L.sz * (j + n + 1) ≤ c.2)
    (h : At' L.head (L.free d0 (p + BitVec.ofNat 64 (L.sz * j)) ++ A) l σ' st) (hr : L.Regs bp p j (n + 1) st.data)
    (last : n = 0 → ∀ st' σ'' l', At' L.exit A l' σ'' st' → reg st'.data .rbp = bp → reg st'.data .rbx = p → Eventually (step1 Host.exe) R st')
    (more : n ≠ 0 → ∀ st' σ'' l', At' L.head A l' σ'' st' → L.Regs bp p (j + 1) n st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  by_cases hh : L.head = L.mid
  · have h' := h
    unfold Lp.free at h'
    rw [ite_eq_left hh, List.nil_append, hh] at h'
    exact mid_step H hpl hfree hSr hw hsz hp hz h' hr last more
  obtain ⟨z, hb, hle, hz56⟩ := h.array H hp hz
  have hb' : (p, z) ∈ l ++ rs := List.mem_append_left _ hb
  have e1 : L.sz * (j + n + 1) = L.sz * j + (L.sz * n + L.sz) := by rw [Nat.add_assoc, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  obtain ⟨hs, ha⟩ := block_got H h.here.kept hb' free_sym (o := L.sz * j) (n := L.sz) (by simp only; omega) (by omega)
  have sum : ∀ a, p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 a = p + BitVec.ofNat 64 (L.sz * j + a) := fun a ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w1 := h.bword H hb' (o := L.sz * j + 0) (by simp only; omega)
  have w2 := h.bword H hb' (o := L.sz * j + 8) (by simp only; omega)
  simp only [← sum] at w1 w2
  obtain ⟨cap, hcap⟩ : ∃ c, c = val d0 (p + BitVec.ofNat 64 (L.sz * j)) := ⟨_, rfl⟩
  obtain ⟨ptr, hptr⟩ : ∃ c, c = val d0 (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 8) := ⟨_, rfl⟩
  have e0 : p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 (L.sz * j) := BitVec.add_zero _
  rw [e0, ← hcap] at w1
  rw [← hptr] at w2
  have h' := h
  unfold Lp.free at h'
  rw [ite_eq_right hh, vecFree_eq, ← hcap, ← hptr, List.append_assoc] at h'
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have e : ∀ {E : Env}, E.vars = ghosts m0 [bp, p, cap, ptr, BitVec.ofNat 64 (n + 1), p + BitVec.ofNat 64 (L.sz * j), gotAddr "free"] → (Sym.var 20).eval E = cap := fun {E} hE ↦ by show E.vars 20 = cap; rw [hE]; rfl
  refine go H hpl h.here.kept (hw.1.resolve_left hh) [bp, p, cap, ptr, BitVec.ofNat 64 (n + 1), p + BitVec.ofNat 64 (L.sz * j), gotAddr "free"] 0 rfl rfl h.here.pc hs ha (.inl rfl) h.here.reach ⟨r1, r2, r3.trans (cur_eval rfl), r4, trivial⟩
    ⟨by show WordAt _ (p + BitVec.ofNat 64 (L.sz * j) + BitVec.ofNat 64 0) 8 _; rw [e0]; exact w1, w2, got_word h.here.kept free_sym, trivial⟩ rfl ⟨rfl, trivial⟩ trivial trivial ⟨trivial, rfl, trivial⟩ rfl
    ⟨fun st' G K ↦ ?_, fun st' G K ↦ ?_, trivial⟩
  · have h0 : cap = 0 := (e rfl).symm.trans ((isE_iff G.conds.1).mp rfl)
    rw [bufOf, ite_eq_left h0, List.nil_append] at h'
    exact mid_step H hpl hfree hSr hw hsz hp hz ⟨h.here.leaf H (fun _ hb ↦ hb) G K rfl rfl, h'.addr, h.sub⟩ ⟨G.regs.1, G.regs.2.1, G.regs.2.2.1.trans (ptr_eval _ _ _), G.regs.2.2.2.1⟩ last more
  · have h0 : cap ≠ 0 := fun hx ↦ Bool.false_ne_true ((isE_iff G.conds.1).mpr ((e rfl).trans hx))
    rw [bufOf, ite_eq_right h0, List.singleton_append] at h'
    obtain ⟨z, l', rfl, e1, e2⟩ := h'.head
    refine Here.free H hfree hSr h.here (fun _ hb ↦ hb) (fun c hc ↦ ⟨hc, List.mem_cons_of_mem _ hc⟩) G K rfl rfl G.regs.2.2.2.2.1 fun st2 σ2 h2 hr2 _ ↦ ?_
    exact mid_step H hpl hfree hSr hw hsz hp hz ⟨h2, e1, e2⟩ ⟨(hr2 .rbp rfl).trans G.regs.1, (hr2 .rbx rfl).trans G.regs.2.1, (hr2 .r15 rfl).trans (G.regs.2.2.1.trans (ptr_eval _ _ _)), (hr2 .r14 rfl).trans G.regs.2.2.2.1⟩ last more

/-- **A loop**, from the element `j` with `n + 1` left. -/
theorem loop_from (hw : L.Ok) (hsz : L.o + 16 ≤ L.sz) (hp : p ∈ A) : ∀ (n j : Nat) {l : List (BitVec 64 × Nat)} {σ' : RtState} {st : MachineState}, (∀ c ∈ bl, c.1 = p → L.sz * (j + n + 1) ≤ c.2) →
    At' L.head ((List.range' j (n + 1)).flatMap (fun i ↦ L.free d0 (p + BitVec.ofNat 64 (L.sz * i))) ++ A) l σ' st → L.Regs bp p j (n + 1) st.data →
    (∀ st' σ'' l', At' L.exit A l' σ'' st' → reg st'.data .rbp = bp → reg st'.data .rbx = p → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero =>
    intro j l σ' st hz h hr cont
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc] at h
    exact turn H hpl hfree hSr hw hsz (List.mem_append_right _ hp) hz h hr (fun _ ↦ cont) fun hx ↦ absurd rfl hx
  | succ n ih =>
    intro j l σ' st hz h hr cont
    rw [List.range'_succ, List.flatMap_cons, List.append_assoc] at h
    exact turn H hpl hfree hSr hw hsz (List.mem_append_right _ hp) hz h hr (fun hx ↦ absurd hx (Nat.succ_ne_zero n)) fun _ st' σ'' l' h' hr' ↦
      ih (j + 1) (by rwa [show j + 1 + n + 1 = j + (n + 1) + 1 by omega]) h' hr' cont

/-- **A whole loop** over the `n` elements at `p`: from its head if there is an element. -/
theorem loop (hw : L.Ok) (hsz : L.o + 16 ≤ L.sz) (hp : p ∈ A) (h0 : n ≠ 0) (hz : ∀ c ∈ bl, c.1 = p → L.sz * n ≤ c.2)
    (h : At' L.head (ProverX64V3Clmul.DropGlue.arrayFree L.sz p n (L.free d0) ++ A) l σ' st) (r1 : reg st.data .rbp = bp) (r2 : reg st.data .rbx = p) (r3 : reg st.data .r15 = p + BitVec.ofNat 64 L.c)
    (r4 : reg st.data .r14 = BitVec.ofNat 64 n) (cont : ∀ st' σ'' l', At' L.exit A l' σ'' st' → reg st'.data .rbp = bp → reg st'.data .rbx = p → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  unfold ProverX64V3Clmul.DropGlue.arrayFree at h
  rw [List.range_eq_range'] at h
  refine loop_from H hpl hfree hSr hw hsz hp n 0 (by rwa [Nat.zero_add]) h ⟨r1, r2, ?_, r4⟩ cont
  rw [r3, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

end

#guard_axioms one_step
#guard_axioms tst_step
#guard_axioms loop

end

end ProverX64V3Clmul.Shim.ProveJoin.LateTail
