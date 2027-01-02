module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.AccLoop
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotLoop
import ProverAsm.Heavy

/-!
# `open`'s reduction of the accumulated slices (x86-64)

- `RedAt`: the loop's head (directive 2432) before element `j` of 4096; `red_loop`: to directive 2473, every element reduced.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.SlotSlices (sliceCalls slotK slotW SlotVec valE accOf slots_total)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (unred wordB byteOf_wordB pair_toNat)
open ProverX64V3Clmul.KeccakGkr.RowsSums (accW limb)

set_option Elab.async false

@[expose] public section

abbrev rdKept : List Reg64 := [.rax, .rbx, .r15]
abbrev rdMm : List (RegMm × List Sym) := [(.mm0, tabS)]
/-- The three limbs are written, and the table is still in its register. -/
def rdMore (S : SState) : Bool := ((List.range 3).all fun q ↦ match S.mem.find? (fun w ↦ decide (w.r = 2 ∧ w.off = 8 * q)) with
  | some w => ProverX64V3Clmul.Runtime.wroteAt 2 (8 * q) 8 w.v S.mem && hasT (rdT q) w.v
  | none => false) && nrm [] rdMm S
def rdS : SState := withB [] (withV rdMm (vS [48, 24] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .var 100⟩, ⟨1, 8, 8, .var 101⟩, ⟨1, 16, 8, .var 102⟩, ⟨1, 24, 8, .var 103⟩, ⟨1, 32, 8, .var 104⟩, ⟨1, 40, 8, .var 105⟩] []
  [(.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 2)), 1, 32), (.bin .add .W64 (.reg .rsi) (.reg .rdi), 2, 16)]))
abbrev rdNx : Sym := .bin .add .W64 (.lit 24) (.reg .rdi)
abbrev rdC : SBool := .not (.cmp .eq .W64 rdNx (.lit 1536))
def toRd (i : Nat) : To := { stop := .at i, regs := (.rdi, rdNx) :: same [.rax, .rbx, .rbp, .r15, .rcx, .rdx, .rsi, .r13], hp := [(2, [(0, 24)])], more := rdMore }
/-- After a slot's 64 elements. -/
def rdO : SState := withB [] (withV rdMm (vS [] [] [(.rsp, .ptr 0 16), (.rbp, .lit 64)] []))
abbrev rdD : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.reg .rdx) (.lit 1)) (.lit 64))
def toRdN : To := { stop := .at 2432, regs := [(.rbp, .lit 64), (.rdi, .lit 0), (.rcx, .bin .add .W64 (.lit 3072) (.reg .rcx)), (.rdx, .bin .add .W64 (.reg .rdx) (.lit 1)),
  (.rsi, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 8))), (.r13, .bin .add .W64 (.lit 64) (.reg .r13))] ++ same [.rax, .rbx, .r15], more := nrm [] rdMm }
def toRdE : To := { stop := .at 2473, regs := (.rbp, .lit 64) :: same [.rax, .rbx, .r15, .r13] }

/-- **Before element `j`**, from `s0`, where the accumulator at `acc` has the bytes `a`. -/
structure RedAt [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (acc slP : BitVec 64) (a : Nat → UInt8) (s0 : MachineState) (j : Nat) (i : Nat) (t : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp pf pv σ i st
  rdi : reg st.data .rdi = BitVec.ofNat 64 (24 * t)
  rcx : reg st.data .rcx = acc + BitVec.ofNat 64 (3072 * (j / 64) + 32)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (j / 64)
  rsi : reg st.data .rsi = slP + BitVec.ofNat 64 (1536 * (j / 64) + 16)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (64 * (j / 64) + 64)
  rax : reg st.data .rax = slP + BitVec.ofNat 64 16
  rbp : reg st.data .rbp = 64#64
  mm : Lanes (st.data.zmms.get512 .mm0) [BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0, BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1]
  ke : Ke c rdKept [(0, 16)] (fun _ ↦ False) (fun q ↦ InRange slP 98304 q) σ σ s0 st
  re : Reaches s0 st

end

public section

theorem okrdI : walkOk [2432, 2462] 2432 rdS [(rdC, false)] [toRd 2432] = true := by decide +kernel
theorem okrdL : walkOk [2432, 2462] 2432 rdS [(rdC, true)] [toRd 2462] = true := by decide +kernel
theorem okrdN : walkOk [2432, 2473] 2462 rdO [(rdD, false)] [toRdN] = true := by decide +kernel
theorem okrdE : walkOk [2432, 2473] 2462 rdO [(rdD, true)] [toRdE] = true := by decide +kernel

theorem half_pair (lo hi : BitVec 64) : ProverX64V3Clmul.KeccakGkr.RowsSums.half false (ProverAsm.FieldE.pair lo hi) = lo ∧ ProverX64V3Clmul.KeccakGkr.RowsSums.half true (ProverAsm.FieldE.pair lo hi) = hi := by
  have h := pair_toNat lo hi
  have h1 := lo.isLt
  have h2 := hi.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq
  · show ((ProverAsm.FieldE.pair lo hi).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, h]; omega
  · show (((ProverAsm.FieldE.pair lo hi) >>> 64).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h]; omega

/-- The words of an element that is not reduced. -/
theorem accW_unred (a : Nat → UInt8) (j : Nat) {q : Nat} (hq : q < 6) : accW (unred a j, unred a j) q = wordB fun u ↦ a (48 * j + 8 * q + u) := by
  interval_cases q
  · exact (half_pair _ _).1
  · exact (half_pair _ _).2
  · exact (half_pair _ _).1
  · exact (half_pair _ _).2
  · exact (half_pair _ _).1
  · exact (half_pair _ _).2

theorem wordB_at {d : DataMem} {p : BitVec 64} {f : Nat → UInt8} (h : ∀ i < 8, d.get? (p + BitVec.ofNat 64 i) = some (f i)) : WordAt d p 8 (wordB f).toNat :=
  wordAt_of_digits (BitVec.isLt _) fun i hi ↦ by
    rw [h i hi, ← byteOf_wordB f hi]
    unfold Sym.byteOf
    rw [Nat.pow_mul]

/-- An element stays where its bytes stay. -/
theorem eAt_keep {d d' : DataMem} {p : BitVec 64} {y : E} (h : EAt d p y) (ha : ∀ t < 24, d'.get? (p + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) : EAt d' p y := by
  have t : ∀ {o n : Nat}, o + 8 ≤ 24 → WordAt d (p + BitVec.ofNat 64 o) 8 n → WordAt d' (p + BitVec.ofNat 64 o) 8 n := fun ho hw ↦ hw.of_agree fun i hi ↦ by rw [Prove.add_add_ofNat]; exact ha _ (by omega)
  obtain ⟨h1, h2, h3⟩ := h.at3
  exact eAt_of3 (t (by decide) h1) (t (by decide) h2) (t (by decide) h3)

theorem ceqF {x y : BitVec 64} (h : x ≠ y) : (!CmpOp.apply .eq .W64 x y) ≠ false := by rw [ceq h]; decide
theorem ceqT {x y : BitVec 64} (h : x = y) : (!CmpOp.apply .eq .W64 x y) ≠ true := by rw [h, ceq_self]; decide
theorem mulW (x : BitVec 64) {m n : Nat} (h : x = BitVec.ofNat 64 m) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 n) = BitVec.ofNat 64 (m * n) := by
  have e : ∀ a b : BitVec 64, BinOp.apply .mul .W64 a b = a * b := fun a b ↦ by simp [BinOp.apply, low_W64, ext_W64]
  rw [h, e]
  exact (BitVec.ofNat_mul m n).symm

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 st : MachineState} {acc slP : BitVec 64} {a : Nat → UInt8} {j : Nat} {R : MachineState → Prop}

/-- What an element's walk leaves: the element, and the loop's registers. -/
theorem RedAt.elem (he : OEntry c) (hS : (slP, 98304) ∈ bl) (hj : j < 4096) (H : RedAt k c lines bl sp pf pv σ acc slP a s0 j 2432 (j % 64) st) (hd : ∀ i < j, EAt st.data.dmem (slP + BitVec.ofNat 64 (24 * i)) (valE a i))
    {i : Nat} {s1 : MachineState}     (W : Went k c lines bl sp pf pv σ (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j)))) (toRd i) st s1) :
    RedAt k c lines bl sp pf pv σ acc slP a s0 j i (j % 64 + 1) s1 ∧ ∀ i < j + 1, EAt s1.data.dmem (slP + BitVec.ofNat 64 (24 * i)) (valE a i) := by
  have hq : ∀ q, (toRd i).Heap (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j)))) q → InRange (slP + BitVec.ofNat 64 (24 * j)) 24 q := fun q h ↦ heap1 (r := 2) rfl rfl h
  have hin : ∀ q, InRange (slP + BitVec.ofNat 64 (24 * j)) 24 q → InRange slP 98304 q := fun q h ↦ inRange_sub h (by omega)
  have sm : ∀ {r : Reg64} {x : BitVec 64}, r ∈ [Reg64.rax, .rbx, .rbp, .r15, .rcx, .rdx, .rsi, .r13] → reg st.data r = x → reg s1.data r = x := fun hr h ↦ W.sam h (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun r ↦ (r, Sym.reg r)) hr))
  have raw := W.raw
  refine ⟨{ at_ := W.at he H.at_ (fun q h ↦ .inr ⟨_, hS, hin q (hq q h)⟩) (.inl rfl) rfl
            rdi := ?_, rcx := sm (by simp) H.rcx, rdx := sm (by simp) H.rdx, rsi := sm (by simp) H.rsi, r13 := sm (by simp) H.r13, rax := sm (by simp) H.rax, rbp := sm (by simp) H.rbp, mm := ?_
            ke := H.ke.tt (W.kd rfl (fun r hr ↦ List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun r ↦ (r, Sym.reg r)) ((by simp : ∀ r ∈ rdKept, r ∈ [Reg64.rax, .rbx, .rbp, .r15, .rcx, .rdx, .rsi, .r13]) r hr))) (fun _ h ↦ h) fun q h ↦ hin q (hq q h))
            re := H.re.trans W.reach }, fun u hu ↦ ?_⟩
  · refine (W.regs (.rdi, rdNx) (List.mem_cons_self ..)).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .rdi) = _
    rw [addW, H.rdi, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  · obtain ⟨S, hm, h1⟩ := raw
    have h1 : rdMore S = true := h1
    have h2 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).2).2 (.mm0, tabS) (List.mem_singleton_self _))
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h2
    have h3 := lanes_of_ok (hm.vregs _ u hu)
    simp only at e
    have h4 : u.map (fun s : Sym ↦ s.eval (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j))))) = [BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0, BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1] := by
      have e' := congrArg (List.map fun s : Sym ↦ s.eval (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j))))) e
      rw [List.map_map] at e'
      refine (List.map_congr_left fun s _ ↦ (hl_eval s).symm).trans e'
    rw [← h4]; exact h3
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with h | rfl
    · refine eAt_keep (hd u h) fun t ht ↦ ?_
      rw [Prove.add_add_ofNat]
      exact H.at_.run.block_keep he hS W.lst (inRange_of_lt _ (by show 24 * u + t < 98304; omega)) id fun h' ↦ not_part (.inl (by omega)) (by omega) (by omega) (hq _ h')
    · obtain ⟨S, hm, h1⟩ := raw
      have h1 : rdMore S = true := h1
      have wd : ∀ q < 3, WordAt s1.data.dmem (slP + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 (8 * q)) 8 (limb (unred a u).reduce q).toNat := fun q hq ↦ by
        have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h1).1 q (List.mem_range.mpr hq)
        split at h
        · next w _ =>
          rw [Bool.and_eq_true] at h
          have e := (hasT_sound (env := VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * u), 48), (slP + BitVec.ofNat 64 (24 * u), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a u, unred a u)))) (f := fun _ ↦ 0) (b := accW (unred a u, unred a u)) rfl h.2).trans
            ((den_rdT _ _).trans (red_acc (unred a u, unred a u) (k := q) (by omega)))
          rw [ite_eq_left hq, Nat.mod_eq_of_lt hq] at e
          rw [← e]
          exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm.bytesAt_write (r := 2) (b := slP + BitVec.ofNat 64 (24 * u)) (sz := 24) rfl (by omega) (ProverX64V3Clmul.Runtime.wroteAt_get h.1))
        · cases h
      have e : lE (unred a u).reduce.toE = (unred a u).reduce := by cases (unred a u).reduce; rfl
      refine eAt_of3 ?_ ?_ ?_ <;> rw [show valE a u = (unred a u).reduce.toE from rfl, e]
      · exact wd 0 (by decide)
      · exact wd 1 (by decide)
      · exact wd 2 (by decide)

/-- **The walk of an element**, to either end. -/
theorem RedAt.walk (hp : Placed openCode k) (he : OEntry c) (hA : (acc, 196608) ∈ bl) (hS : (slP, 98304) ∈ bl) (hne : acc ≠ slP) (R0 : ORun c lines bl sp pf pv σ s0.data) (ha : ∀ i < 196608, s0.data.dmem.get? (acc + BitVec.ofNat 64 i) = some (a i))
    (hj : j < 4096) (H : RedAt k c lines bl sp pf pv σ acc slP a s0 j 2432 (j % 64) st) (hd : ∀ i < j, EAt st.data.dmem (slP + BitVec.ofNat 64 (24 * i)) (valE a i))
    (c1 : ∀ s1, j % 64 ≠ 63 → RedAt k c lines bl sp pf pv σ acc slP a s0 j 2432 (j % 64 + 1) s1 → (∀ i < j + 1, EAt s1.data.dmem (slP + BitVec.ofNat 64 (24 * i)) (valE a i)) → Eventually (step1 Host.exe) R s1)
    (c2 : ∀ s1, j % 64 = 63 → RedAt k c lines bl sp pf pv σ acc slP a s0 j 2462 (j % 64 + 1) s1 → (∀ i < j + 1, EAt s1.data.dmem (slP + BitVec.ofNat 64 (24 * i)) (valE a i)) → Eventually (step1 Host.exe) R s1) : Eventually (step1 Host.exe) R st := by
  have A := H.at_
  have hap := ap2 (r := (acc + BitVec.ofNat 64 (48 * j), 48)) (s := (slP + BitVec.ofNat 64 (24 * j), 24)) [1] (Sub.apart he A.run hA hS (fun e ↦ hne (congrArg Prod.fst e)) (Sub.refl _) (Sub.refl _) (o := 48 * j) (o' := 24 * j) (m := 48) (m' := 24) (by decide) (by decide) (by show 48 * j + 48 ≤ 196608; omega) (by show 24 * j + 24 ≤ 98304; omega))
  have r1 : Reg1 c.dc st.data (acc + BitVec.ofNat 64 (48 * j), 48) := Sub.reg he A.run hA (Sub.refl _) (by decide) (by show 48 * j + 48 ≤ 196608; omega)
  have r2 : Reg1 c.dc st.data (slP + BitVec.ofNat 64 (24 * j), 24) := Sub.reg he A.run hS (Sub.refl _) (by decide) (by show 24 * j + 24 ≤ 98304; omega)
  have hb : ∀ i < 196608, st.data.dmem.get? (acc + BitVec.ofNat 64 i) = some (a i) := fun i hi ↦
    (R0.block_keep he hA H.ke.lst (inRange_of_lt _ hi) id (R0.blk_off he hS hA (fun e ↦ hne (congrArg Prod.fst e).symm) (inRange_of_lt _ hi))).trans (ha i hi)
  have wq : ∀ q < 6, WordAt st.data.dmem (acc + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (8 * q)) 8 (slNv (fun _ ↦ 0) (accW (unred a j, unred a j)) (100 + q)).toNat := fun q hq ↦ by
    rw [show slNv (fun _ ↦ 0) (accW (unred a j, unred a j)) (100 + q) = accW (unred a j, unred a j) q from by unfold slNv; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left], accW_unred a j hq, Prove.add_add_ofNat]
    exact wordB_at fun i hi ↦ by rw [Prove.add_add_ofNat]; exact hb _ (by omega)
  have al : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j)))) =
      (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j)))).base p.2.1 + BitVec.ofInt 64 p.2.2)
      [(.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rdi) (.lit 2)), 1, 32), (.bin .add .W64 (.reg .rsi) (.reg .rdi), 2, 16)] := by
    refine ⟨?_, ?_, trivial⟩
    · show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (reg st.data .rdi) (BitVec.ofNat 64 2)) = acc + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 32
      rw [addW, mulW _ H.rdi, H.rcx, Prove.add_add_ofNat, Prove.add_add_ofNat]
      exact congrArg (acc + BitVec.ofNat 64 ·) (by omega)
    · show BinOp.apply .add .W64 (reg st.data .rsi) (reg st.data .rdi) = slP + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16
      rw [addW, H.rdi, H.rsi, Prove.add_add_ofNat, Prove.add_add_ofNat]
      exact congrArg (slP + BitVec.ofNat 64 ·) (by omega)
  have hB : ∀ i q, (toRd i).Heap (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] [1] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j)))) q → Ours c bl q := fun i q h ↦
    .inr ⟨_, hS, inRange_sub (heap1 (r := 2) rfl rfl h) (by show 24 * j + 24 ≤ 98304; omega)⟩
  have e24 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .rdi) = BitVec.ofNat 64 (24 * (j % 64 + 1)) := by rw [addW, H.rdi, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
  by_cases ht : j % 64 = 63
  · refine A.goW hp he [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j))) (known := []) (walkOk.ex okrdL) ⟨rfl, rfl, trivial⟩ rfl ⟨r1, r2, trivial⟩ hap trivial
      ⟨wq 0 (by decide), wq 1 (by decide), wq 2 (by decide), wq 3 (by decide), wq 4 (by decide), wq 5 (by decide), trivial⟩ al ⟨H.mm, trivial⟩ trivial ⟨?_, trivial⟩ ⟨hB 2462, trivial⟩ ⟨fun s1 _ W ↦ ?_, trivial⟩
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .rdi)) (BitVec.ofNat 64 1536)) ≠ true
      exact ceqT (by rw [e24, ht])
    · obtain ⟨h1, h2⟩ := H.elem he hS hj hd W
      exact c2 s1 ht h1 h2
  · refine A.goW hp he [(acc + BitVec.ofNat 64 (48 * j), 48), (slP + BitVec.ofNat 64 (24 * j), 24)] (slNv (fun _ ↦ 0) (accW (unred a j, unred a j))) (known := []) (walkOk.ex okrdI) ⟨rfl, rfl, trivial⟩ rfl ⟨r1, r2, trivial⟩ hap trivial
      ⟨wq 0 (by decide), wq 1 (by decide), wq 2 (by decide), wq 3 (by decide), wq 4 (by decide), wq 5 (by decide), trivial⟩ al ⟨H.mm, trivial⟩ trivial ⟨?_, trivial⟩ ⟨hB 2432, trivial⟩ ⟨fun s1 _ W ↦ ?_, trivial⟩
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg st.data .rdi)) (BitVec.ofNat 64 1536)) ≠ false
      rw [e24]
      have h64 : j % 64 < 64 := Nat.mod_lt _ (by decide)
      refine ceqF fun e ↦ ?_
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have e15 : (BitVec.ofNat 64 1536).toNat = 1536 := rfl
      omega
    · obtain ⟨h1, h2⟩ := H.elem he hS hj hd W
      exact c1 s1 ht h1 h2

/-- **The loop**: the `4096` elements are reduced. -/
theorem red_loop (hp : Placed openCode k) (he : OEntry c) (hA : (acc, 196608) ∈ bl) (hS : (slP, 98304) ∈ bl) (hne : acc ≠ slP) (R0 : ORun c lines bl sp pf pv σ s0.data) (ha : ∀ i < 196608, s0.data.dmem.get? (acc + BitVec.ofNat 64 i) = some (a i))
    (cont : ∀ st', AtL k c lines bl sp pf pv σ 2473 st' → reg st'.data .r13 = 4096#64 → (∀ i < 4096, EAt st'.data.dmem (slP + BitVec.ofNat 64 (24 * i)) (valE a i)) → Ke c rdKept [(0, 16)] (fun _ ↦ False) (fun q ↦ InRange slP 98304 q) σ σ s0 st' → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') :
    ∀ (n j : Nat) (st : MachineState), j + n + 1 = 4096 → RedAt k c lines bl sp pf pv σ acc slP a s0 j 2432 (j % 64) st → (∀ i < j, EAt st.data.dmem (slP + BitVec.ofNat 64 (24 * i)) (valE a i)) → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero =>
    intro j st hj H hd
    obtain rfl : j = 4095 := by omega
    refine H.walk hp he hA hS hne R0 ha (by decide) hd (fun _ h ↦ absurd (by decide) h) fun s1 _ H1 h1 ↦ ?_
    refine H1.at_.goW hp he [] (fun _ ↦ 0) (ro := []) (known := [(.rbp, .lit 64)]) (walkOk.ex okrdE) trivial rfl trivial ap_nil ⟨H1.rbp, trivial⟩ trivial trivial ⟨H1.mm, trivial⟩ trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s2 A2 W ↦ ?_, trivial⟩
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg s1.data .rdx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 64)) ≠ true
      exact ceqT (by rw [addW, H1.rdx]; rfl)
    · have B := W.blocks he H1.at_.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
      refine cont s2 A2 ((W.sam H1.r13 (by simp [toRdE, same])).trans rfl) (fun i hi ↦ eAt_keep (h1 i hi) fun t ht ↦ ?_) (H1.ke.tt (W.kd rfl (by simp [toRdE, same]) (fun _ h ↦ h) fun q h ↦ absurd h (heap0 rfl))) (H1.re.trans W.reach)
      rw [Prove.add_add_ofNat]
      exact B _ hS _ (inRange_of_lt _ (by show 24 * i + t < 98304; omega))
  | succ n ih =>
    intro j st hj H hd
    refine H.walk hp he hA hS hne R0 ha (by omega) hd (fun s1 ht H1 h1 ↦ ?_) fun s1 ht H1 h1 ↦ ?_
    · have e1 : (j + 1) / 64 = j / 64 := by omega
      have e2 : (j + 1) % 64 = j % 64 + 1 := by omega
      refine ih (j + 1) s1 (by omega) ?_ h1
      rw [e2]
      exact { at_ := H1.at_, rdi := H1.rdi, rcx := by rw [e1]; exact H1.rcx, rdx := by rw [e1]; exact H1.rdx, rsi := by rw [e1]; exact H1.rsi, r13 := by rw [e1]; exact H1.r13, rax := H1.rax, rbp := H1.rbp, mm := H1.mm, ke := H1.ke, re := H1.re }
    · refine H1.at_.goW hp he [] (fun _ ↦ 0) (ro := []) (known := [(.rbp, .lit 64)]) (walkOk.ex okrdN) trivial rfl trivial ap_nil ⟨H1.rbp, trivial⟩ trivial trivial ⟨H1.mm, trivial⟩ trivial ⟨?_, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s2 A2 W ↦ ?_, trivial⟩
      · show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg s1.data .rdx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 64)) ≠ false
        rw [addW, H1.rdx, ← BitVec.ofNat_add]
        refine ceqF fun e ↦ ?_
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have e15 : (BitVec.ofNat 64 64).toNat = 64 := rfl
        omega
      · have B := W.blocks he H1.at_.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
        have e1 : (j + 1) / 64 = j / 64 + 1 := by omega
        have e2 : (j + 1) % 64 = 0 := by omega
        refine ih (j + 1) s2 (by omega) ?_ fun i hi ↦ eAt_keep (h1 i hi) fun t ht ↦ ?_
        · rw [e2]
          exact
            { at_ := A2
              rdi := W.regs (.rdi, .lit 0) (by simp [toRdN])
              rcx := (W.regs (.rcx, .bin .add .W64 (.lit 3072) (.reg .rcx)) (by simp [toRdN])).trans (by
                show BinOp.apply .add .W64 (BitVec.ofNat 64 3072) (reg s1.data .rcx) = _
                rw [addW, H1.rcx, BitVec.add_comm, Prove.add_add_ofNat]
                exact congrArg (acc + BitVec.ofNat 64 ·) (by omega))
              rdx := (W.regs (.rdx, .bin .add .W64 (.reg .rdx) (.lit 1)) (by simp [toRdN])).trans (by
                show BinOp.apply .add .W64 (reg s1.data .rdx) (BitVec.ofNat 64 1) = _
                rw [addW, H1.rdx, e1, BitVec.ofNat_add])
              rsi := (W.regs (.rsi, .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 8))) (by simp [toRdN])).trans (by
                show BinOp.apply .add .W64 (reg s1.data .rax) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg s1.data .r13) (BinOp.apply .mul .W64 (reg s1.data .r13) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
                rw [addW, mulW (m := (64 * (j / 64) + 64) * 3) _ (by rw [addW, mulW _ H1.r13, H1.r13, ← BitVec.ofNat_add]; exact congrArg _ (by omega)), H1.rax, Prove.add_add_ofNat]
                exact congrArg (slP + BitVec.ofNat 64 ·) (by omega))
              r13 := (W.regs (.r13, .bin .add .W64 (.lit 64) (.reg .r13)) (by simp [toRdN])).trans (by
                show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (reg s1.data .r13) = _
                rw [addW, H1.r13, ← BitVec.ofNat_add]
                exact congrArg _ (by omega))
              rax := W.sam H1.rax (by simp [toRdN, same])
              rbp := W.regs (.rbp, .lit 64) (by simp [toRdN])
              mm := W.lanes (rg := []) (vr := rdMm) rfl (r := .mm0) (ls := tabS) (List.mem_singleton_self _)
              ke := H1.ke.tt (W.kd rfl (by simp [toRdN, same]) (fun _ h ↦ h) fun q h ↦ absurd h (heap0 rfl))
              re := H1.re.trans W.reach }
        · rw [Prove.add_add_ofNat]
          exact B _ hS _ (inRange_of_lt _ (by show 24 * i + t < 98304; omega))

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.red_loop
