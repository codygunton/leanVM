module

public import ProverAsm.Bus.X64.LeafFill.RowTerms

/-!
# `LeafBlock::fill`: the rows' loop

- `uv_step`: a row's sums reduced, the constant added (and the slot's old content, when the block adds), the slot written, the power times `g`;
- `sh_step`: the loop's head, which at the first row skips the slots that the lanes did; `rows_loop`: all the rows, to the return (`Fin`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (srcVal colAt Source)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

@[expose] public section

/-- **The return**: what the whole run leaves, the output the model's. -/
def Fin [Kraken.Labels] (x : Ctx) (st : MachineState) : Prop :=
  st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ SavedRel (rtRel x.σ0.own) x.m0 st.data ∧
    SameOutside x.m0.dmem st.data.dmem (fun q ↦ (x.fb.toNat ≤ q.toNat ∧ q.toNat < x.fb.toNat + 320) ∨ x.OutB q ∨ x.HeapB q ∨ Oo x q ∨ Unm x.m0 q) ∧
    (∃ σ, Now x σ st.data ∧ BfAt x none σ st.data) ∧ reg st.data .rax = x.op ∧ reg st.data .rdx = reg x.m0 .rcx ∧
    SlotsAt st.data.dmem x.op (x.lb.fill x.z0 x.out x.colsA)

end

public section

theorem xor3 (a u s : BitVec 64) : (a ^^^ u) ^^^ s = u ^^^ (a ^^^ s) := by
  rw [BitVec.xor_comm a u, BitVec.xor_assoc]

theorem uNib_eval [Kraken.Labels] {env : Env} {c : Nat} (hc : c < 3) :
    (uHi c).eval env = env.vars (161 + 2 * c) ∧ (uNib c).eval env = spill ((uHi c).eval env >>> 60) := by
  have h16 := nib_lt (env.vars 165)
  have e0 : (uHi 0).eval env = env.vars 161 := joinS_eval (.var 161)
  have e1 : (uHi 1).eval env = env.vars 163 := joinS_eval (.var 163)
  have e2 : (uHi 2).eval env = env.vars 165 := rfl
  have t : (Sym.un .trunc .W32 (shr60 (.var 165))).eval env = env.vars 165 >>> 60 := by
    show UnOp.apply .trunc .W32 ((shr60 (.var 165)).eval env) = _
    rw [shr60_eval]
    show UnOp.apply .trunc .W32 (env.vars 165 >>> 60) = _
    generalize env.vars 165 >>> 60 = v at h16
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
    omega
  have n0 : (uNib 0).eval env = spill ((uHi 0).eval env >>> 60) := nib2_eval (his := [uHi 0, uHi 1]) (j := 0) (h := uHi 0) (by decide) rfl
  have n1 : (uNib 1).eval env = spill ((uHi 1).eval env >>> 60) := nib2_eval (his := [uHi 0, uHi 1]) (j := 1) (h := uHi 1) (by decide) rfl
  have n2 : (uNib 2).eval env = spill ((uHi 2).eval env >>> 60) := by
    rw [e2]
    exact shuf2_eval (lm := [.un .trunc .W32 (shr60 (.var 165))]) (j := 0) (by decide) t h16
  match c, hc with
  | 0, _ => exact ⟨e0, n0⟩
  | 1, _ => exact ⟨e1, n1⟩
  | 2, _ => exact ⟨e2, n2⟩

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The step that writes a row's slot.** -/
theorem uv_writes (hx : Ok x) {j : Nat} (hA : At k x bf uv (UvQ x j) g st) {S : SState} {st' : MachineState}
    (hm : Match (uv.envAt k g st.data) S st'.data) (hw : writesWithin S [(0, 0, 320), (8, 0, 24)] = true) (hok : rowOk S x.lb.onto = true) :
    SlotsAt st'.data.dmem x.op (x.rowsA (j + 1)).1 ∧ ∀ a, InLim (uv.envAt k g st.data) [(8, 0, 24)] a → x.OutB a := by
  obtain ⟨-, hL, hS⟩ := hA.p
  have hro := hL.rows hx
  have hsz := rowsA_lt x j
  have hsame := leaf_same hA hm hw (by decide)
  have hr8 : (uv.envAt k g st.data).regions[8]? = some (x.op + BitVec.ofNat 64 (24 * (x.dn + j)), 24) := by
    rw [env_reg (A := uv) (r := 8) (j := 155) (n := 24) rfl, hL.g155]
  have hout := inK_out hx (o := 24 * (x.dn + j)) (len := 24) (by omega) (by decide)
  have hlim : ∀ a, InLim (uv.envAt k g st.data) [(8, 0, 24)] a → InRange (x.op + BitVec.ofNat 64 (24 * (x.dn + j))) 24 a := fun a ha ↦ lim_in hr8 hout.1 ha
  refine ⟨?_, fun a h ↦ out_of_range hout (hlim a h)⟩
  have hsucc := rowsA_succ (x := x) j
  have hlt : x.dn + j < (x.rowsA j).1.size := by omega
  refine slots_step (b := x.dn + j) (m := 1) hL.sl (hm.kept_ro hA.wf) hsame (by rw [hsucc]; simp) (by omega) (fun q hq hr ↦ ?_) (fun p hp ↦ ?_)
    fun l hl v hv ↦ ?_
  · rcases hq with hq | hq
    · exact (kb_disj hx (k1 := .frm) (k2 := .out) (by decide) hq (by show InRange _ _ _; rw [← hsz]; exact hr)).elim
    · exact hlim q hq
  · rw [hsucc, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_right (by omega)]
  · obtain rfl : l = 0 := by omega
    rw [hsucc, Array.set!_eq_setIfInBounds, Nat.add_zero, Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left hlt, Option.some.injEq,
      getElem!_pos (x.rowsA j).1 (x.dn + j) hlt] at hv
    have := slot_leaf (o := 0) (v := v) hm hr8 (by decide) hout.1 fun c hc ↦ ?_
    · rw [BitVec.add_zero] at this; exact this
    · have h1 := List.all_eq_true.mp hok c (List.mem_range.mpr hc)
      split at h1
      case h_2 => cases h1
      case h_1 w hwd =>
      refine ⟨w, by rw [Nat.zero_add]; exact hwd, ?_⟩
      obtain ⟨e1, e2⟩ := uNib_eval (env := uv.envAt k g st.data) hc
      rw [red_eval h1 e2, e1]
      show _ ^^^ red (g (160 + 2 * c)) (g (161 + 2 * c)) = _
      rw [hS c hc]
      have hk : g (71 + c) = lm x.lb.constPart c := by
        interval_cases c
        · exact hL.kg.1
        · exact hL.kg.2.1
        · exact hL.kg.2.2.1
      unfold ProverAsm.Model.Bus.Leaves.LeafBlock.rowSlot at hv
      by_cases ho : x.lb.onto = true
      · rw [ite_eq_left ho] at hv ⊢
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hv
        have hold := hL.sl.2.2 (x.dn + j) hlt u hu
        have hld : (Sym.load 8 (8 * c) 8).eval (uv.envAt k g st.data) = lm u c := by
          refine load_lm (o' := 0) hr8 (Nat.zero_add _).symm hc ?_ ?_
          · rw [BitVec.add_zero]; exact hout.1
          · rw [BitVec.add_zero]; exact hold
        show (g (71 + c) ^^^ ((Sym.load 8 (8 * c) 8).eval _ ^^^ 0#64)) ^^^ _ = _
        rw [hld, hk, lm_add, lm_add, BitVec.xor_zero]
        exact xor3 _ _ _
      · rw [ite_eq_right ho] at hv ⊢
        obtain rfl := Option.some.inj hv
        show (g (71 + c) ^^^ 0#64) ^^^ _ = _
        rw [hk, lm_add, BitVec.xor_zero]

theorem gS_eval {env : Env} {v : Sym} {n : Nat} (h : v.eval env = gWord n) : (gS v).eval env = gWord (n + 1) := by
  show BinOp.apply .xor .W64 (BinOp.apply .and .W32 (BinOp.apply .sar .W64 (v.eval env) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27))
    (BinOp.apply .add .W64 (v.eval env) (v.eval env)) = ProverX64V3Clmul.Pool.GPowers.mulByG (gWord n)
  rw [h]
  generalize gWord n = v
  have hs : shiftCount .W64 (BitVec.ofNat 64 63) = 63 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  unfold ProverX64V3Clmul.Pool.GPowers.mulByG
  rw [BitVec.xor_comm, show v + v = v <<< 1 by bv_omega]
  congr 1
  cases hm : v.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false hm, show v >>> 63 = 0#64 from BitVec.eq_of_toNat_eq (by
      have := BitVec.msb_eq_false_iff_two_mul_lt.mp hm
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      show _ = 0
      omega)]
    rfl
  · rw [BitVec.sshiftRight_eq_of_msb_true hm, show ~~~v >>> 63 = 0#64 from BitVec.eq_of_toNat_eq (by
      have := BitVec.msb_eq_true_iff_two_mul_ge.mp hm
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_not]
      show _ = 0
      omega)]
    rfl

end

end

end ProverAsm.Bus.X64.LeafFill
